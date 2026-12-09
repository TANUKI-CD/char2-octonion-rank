"""Generate the Lean certificates for the characteristic-two border-rank exclusion.

All coordinates in the certificate use the Zorn order. Lean checks the flag
equations, equality paths, and all bounds from the encoded tables.
"""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import product
from pathlib import Path

import check_border_apolarity as ap


DEST = Path(__file__).resolve().parents[1] / 'lean/OctonionRank/BorderRank/Certificate'
MODES = ('First', 'Second', 'Third')
ORDER = ((0, 2, 4, 6, 3, 5, 7, 1),
         tuple(ap.ODD.index(v) for v in (14, 2, 4, 8, 13, 11, 7, 1)),
         tuple(ap.EVEN.index(v) for v in (15, 3, 5, 9, 12, 10, 6, 0)))
WEIGHTS = [[ap.WEIGHTS[m][i] for i in ORDER[m]] for m in range(3)]


def pack(values, width):
    return sum(x << (j*width) for j, x in enumerate(values))


def packed_partition(reps):
    return pack(reps, len(reps).bit_length())


def to_partition(rows, n=64):
    """Convert a disjoint-support row basis to a representative per coordinate."""
    out = [n]*n
    for v in rows:
        positions = list(ap.bits(v))
        for i in positions:
            assert out[i] == n
            out[i] = positions[0]
    return tuple(out)


def cycle(a, h, pair):
    i, j = divmod(pair, 8)
    return ((i*8+j)*8+h, (h*8+i)*8+j, (j*8+h)*8+i)[a]


def split(a, cell):
    i, j, h = cell//64, cell//8 % 8, cell % 8
    return ((h, 8*i+j), (i, 8*j+h), (j, 8*h+i))[a]


def slice_rep(a, P, cell):
    h, pair = split(a, cell)
    return 512 if P[pair] == 64 else cycle(a, h, P[pair])


def forest(links):
    """Breadth-first paths from all coordinates to their common representative."""
    edges = [set() for _ in range(513)]
    for i in range(512):
        for j in links(i):
            edges[i].add(j)
            edges[j].add(i)
    parents, depths, reps = {}, {}, {}
    for root in [512, *range(512)]:
        if root in reps:
            continue
        parents[root], depths[root], reps[root] = root, 0, root
        queue = deque([root])
        while queue:
            i = queue.popleft()
            for j in sorted(edges[i]):
                if j not in reps:
                    parents[j], depths[j], reps[j] = i, 1+depths[i], root
                    queue.append(j)
    return tuple(tuple(x[j] for j in range(512)) for x in (reps, parents, depths))


@lru_cache(None)
def prolong_forest(P, s):
    def links(i):
        a, b, h = i//64, i//8 % 8, i % 8
        yield slice_rep(0, P, i)
        yield (a*8+h)*8+b if s else (h*8+b)*8+a
    return forest(links)


def common_forest(family):
    return forest(lambda i: (slice_rep(a, p, i) for a, p in enumerate(family)))


def projection_rows(reps, h):
    rows = defaultdict(int)
    for p in range(64):
        r = reps[8*p+h]
        if r < 512:
            rows[r] |= 1 << p
    return tuple(rows.values())


def lean_list(xs):
    return '[' + ', '.join(map(str,xs)) + ']'


def vector(xs):
    return '!' + lean_list(xs)


def path_value(path):
    reps, parent, depths = path
    return f'⟨⟨{packed_partition(reps)}⟩, ⟨{packed_partition(parent)}⟩, {pack(depths,10)}⟩'


def comparisons(representatives, block):
    """Restrict the partition equations to the coordinates of one weight."""
    slots = {coordinate: t + 1 for t, coordinate in enumerate(block)}
    pairs = [(slots.get(i, 0), slots.get(rep, 0)) for i, rep in enumerate(representatives)]
    return list(dict.fromkeys((i, j) for i, j in pairs if i != j))


def ordered_blocks(a):
    weights = defaultdict(list)
    for i,j in product(range(8), repeat=2):
        w = ap.plus(WEIGHTS[a][i],WEIGHTS[(a+1)%3][j])
        grade = sum(x*y for x,y in zip(w,(4096,256,16,1)))
        weights[grade].append(8*i+j)
    return [weights[k] for k in sorted(weights)]


def head_witnesses(representatives, blocks, ops):
    """Select at most four independent equations in each weight block."""
    all_witness = []
    for block in blocks:
        pivots = {}
        cert = []
        for r in range(4):
            columns = [ops[2*r][i] ^ ops[2*r+1][i] for i in block]
            for i, rep in enumerate(representatives):
                # Pull the equation x[i] = x[rep] back through the root action.
                form = sum((((x >> i) ^ (x >> rep)) & 1) << j
                           for j, x in enumerate(columns))
                v = form
                while v and v.bit_length() in pivots:
                    v ^= pivots[v.bit_length()]
                if v:
                    pivots[v.bit_length()] = v
                    cert.append(64*r+i+1)
        all_witness.extend(cert+[0]*(4-len(cert)))
    return pack(all_witness,9)


def source(module, imports, body):
    path = DEST / (module + '.lean')
    path.parent.mkdir(parents=True, exist_ok=True)
    content = (''.join(f'import OctonionRank.BorderRank.{i}\n' for i in imports)
               + '\n/-! Generated finite certificate. See `code/generate_border_certificate.py`. -/\n'
               + 'set_option Elab.async false\n\nnamespace OctonionRank.BorderApolarity.Certificate\n'
               + 'open BorderPartition Module Submodule\n\n'
               + body + '\nend OctonionRank.BorderApolarity.Certificate\n')
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


class ModeProof:
    """Build the flags, prolongations, and surviving planes for one cyclic pair."""
    def __init__(self, a):
        self.a = a
        self.name = MODES[a]
        self.pair = ap.Pair(a, WEIGHTS)
        self.blocks = ordered_blocks(a)
        self.spaces = {}
        self.paths = {}
        self.flags = {}
        self.terminals = {}
        self.rational = set()
        self.seed = self.reg(self.pair.slices)
        self.final = [self.reg(E) for E in ap.candidates(self.pair, 15)]

    def reg(self, E):
        if E not in self.spaces:
            self.spaces[E] = f'p{len(self.spaces)}'
            to_partition(E)
        return E

    def label(self, E):
        return self.spaces[E]

    def branches(self, L, T):
        if (L,T) in self.flags:
            return self.flags[L,T]
        branches = []
        for w,H in self.pair.heads(T):
            pos = next(ap.bits(H[0]))
            k = next(i for i,b in enumerate(self.blocks) if pos in b)
            Q = self.reg(ap.span((*L,*H)))
            # The arbitrary vector is in the old threshold plus this head;
            # at a new weight the old threshold and the seed agree.
            branches.append((k,Q))
        branches.sort()
        self.flags[L,T] = branches
        return branches

    def rational_case(self, Q):
        self.rational.add(Q)
        if Q not in self.final:
            for s in (False, True):
                path = self.getpath(Q,s)
                if len(set(path[0])-{512}) < 15:
                    break
            else:
                raise ValueError('unclassified rational candidate')

    def getpath(self, P,s):
        if (P,s) not in self.paths:
            self.paths[P,s] = prolong_forest(to_partition(P),s)
        return self.paths[P,s]

    def terminal(self, L,U,k):
        """Record the two prolongation tests for a one-dimensional extension of L."""
        if len(U)==15:
            self.rational_case(U)
            return
        assert len(L)==14 and len(U) in (16,17)
        key = L,U,k
        if key in self.terminals:
            return
        sides = []
        for s in (False, True):
            small,large = self.getpath(L,s),self.getpath(U,s)
            G = [self.reg(ap.span((*L,*projection_rows(large[0],h)))) for h in range(8)]
            sides.append((len(set(small[0])-{512}),G))
        self.terminals[key] = sides

    def visit(self, L):
        """Extend a flag from L, branching by the weight of its next vector."""
        if (L,L) in self.flags:
            return
        for k,Q in self.branches(L,L):
            if len(L) == 14:
                self.terminal(L,Q,k)
            elif len(Q) == len(L)+1:
                self.visit(Q)
            else:
                assert len(L)==13 and len(Q)==15
                self.rational_case(Q)
                for _,B in self.branches(L,Q):
                    assert len(B)==14
                    U=self.reg(ap.span((*B,*Q)))
                    self.terminal(B,U,k)

    def module(self, name, deps, body):
        source(f'{self.name}/{name}',deps, f'namespace {self.name}\n\n'+body+f'\nend {self.name}\n')

    def dep(self, name):
        return f'Certificate.{self.name}.{name}'

    def spaces_source(self):
        lines = ['set_option maxRecDepth 12000', 'set_option maxHeartbeats 2000000', '']
        for E,p in self.spaces.items():
            lines += [f'def {p} : PairPartition := ⟨{packed_partition(to_partition(E))}⟩',
                      f'theorem dim_{p} {{K : Type*}} [Field K] : finrank K (pairPlane K {p}) = {len(E)} :=',
                      f'  (finrank_space pairIndex {p} (by decide)).trans (by decide)', '']
        lines += ['def family : Fin 6 → PairPartition := '+vector(map(self.label,self.final)),
                  'def Fits {K : Type*} [Field K] (E : PairSpace K) := ∃ i, E ≤ pairPlane K (family i)']
        self.module('Spaces',['SliceSeed','LineCertificate'],'\n'.join(lines))

    def path_sources(self):
        parts = []
        for (E,s),C in self.paths.items():
            p=self.label(E)
            name=f'{p}_{int(s)}'
            flag=str(s).lower()
            d=len(set(C[0])-{512})
            parts.append(f'''def path_{name} : Paths 512 := {path_value(C)}
theorem closure_{name} {{K : Type*}} [Field K] :
    prolongation (pairPlane K {p}) {flag} ≤ space tripleIndex K path_{name}.result :=
  prolongation_paths {p} {flag} path_{name} (by decide +kernel)
theorem bound_{name} {{K : Type*}} [Field K] : finrank K (prolongation (pairPlane K {p}) {flag}) ≤ {d} := by
  apply (finrank_mono (closure_{name} (K := K))).trans
  rw [finrank_space tripleIndex path_{name}.result (by decide +kernel)]
  decide
''')
        chunks=[]
        for i in range(0,len(parts),6):
            name=f'Paths{i//6}'
            self.module(name,[self.dep('Spaces')], 'set_option maxRecDepth 20000\nset_option maxHeartbeats 3000000\n\n'+'\n'.join(parts[i:i+6]))
            chunks.append(self.dep(name))
        self.module('Paths',chunks,'')

    def rational_sources(self):
        lines=[]
        for Q in sorted(self.rational,key=self.label):
            q=self.label(Q)
            lines.append(f'theorem rational_{q} {{K : Type*}} [Field K] [CharP K 2] {{E : PairSpace K}} '
                         f'(_h : PairConditions {self.a} E) (he : E ≤ pairPlane K {q}) : Fits E := by')
            if Q in self.final:
                lines.append(f'  exact ⟨{self.final.index(Q)}, he⟩\n')
            else:
                s=next(s for s in (False,True) if (Q,s) in self.paths and len(set(self.paths[Q,s][0])-{512})<15)
                lines += [f'  have hl := (_h.prolong {str(s).lower()}).trans ((finrank_mono (prolongation_mono he _)).trans (bound_{q}_{int(s)}))',
                          '  omega\n']
        self.module('Rational',[self.dep('Paths')],'\n'.join(lines))

    def colortest(self,E,k):
        return '⟨'+self.label(E)+', '+lean_list(f'({i},{j})' for i,j in comparisons(to_partition(E),self.blocks[k]))+'⟩'

    def line_name(self,L,U,k):
        return f'line_{self.label(L)}_{self.label(U)}_{k}'

    def terminal_sources(self):
        modules=[]
        for index,((L,U,k),sides) in enumerate(self.terminals.items()):
            l,u = self.label(L),self.label(U)
            T=self.line_name(L,U,k)
            finalists=[E for E in self.final if all(not ap.reduce_row(E,v) for v in L)]
            body=[f'private def low : ColorTest := {self.colortest(L,k)}',
                  f'private def upper : ColorTest := {self.colortest(U,k)}']
            for s,(d,G) in enumerate(sides):
                body += [f'private def side{s} : SliceTests := ⟨{d}, '+vector(self.colortest(E,k) for E in G)+'⟩']
            body += ['private def sides (s : Bool) := if s then side1 else side0',
                     'private def finalTests : List ColorTest := '+lean_list(self.colortest(E,k) for E in finalists), '',
                     f'theorem {T} {{K : Type*}} [Field K] [CharP K 2] {{E : PairSpace K}} (h : PairConditions {self.a} E)',
                     f'    (hL : pairPlane K {l} ≤ E) (hU : E ≤ pairPlane K {u})',
                     f'    (z : Fin 4 → K) (hx : param (blocks {self.a} {k}) z ∈ E)',
                     f'    (hn : param (blocks {self.a} {k}) z ∉ pairPlane K {l}) : Fits E := by',
                     f'  have htested := finish_line {self.a} {k} low upper sides finalTests (by decide +kernel) (by decide +kernel)',
                     '    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hU',
                     f'    (by change finrank K E = finrank K (pairPlane K {l}) + 1; rw [h.dim, dim_{l}])',
                     '    h.prolong',f'    (by intro d; cases d; exact bound_{l}_0; exact bound_{l}_1)',
                     '    (by intro d h; apply space_le; revert d h; decide +kernel)',
                     '    (by intro d x hx h; cases d']
            for s in (0,1):
                body += [f'        · apply sliceCheck_sound path_{u}_{s}.result h _ _ (closure_{u}_{s} hx)',
                         '          revert h; decide +kernel']
            body += ['    ) z hx hn', '  obtain ⟨t, ht, he⟩ := htested']
            if not finalists:
                body += ['  exact (List.not_mem_nil ht).elim']
            else:
                body += ['  simp only [finalTests, List.mem_cons, List.not_mem_nil, or_false] at ht',
                         '  rcases ht with '+ ' | '.join('rfl' for _ in finalists)]
                body += [f'  '+('· ' if len(finalists)>1 else '')+f'exact ⟨{self.final.index(E)}, he⟩' for E in finalists]
            name=f'Line{index}'
            self.module(name,[self.dep('Rational')], 'set_option maxRecDepth 20000\nset_option maxHeartbeats 5000000\n\n'+'\n'.join(body))
            modules.append(self.dep(name))
        self.module('Lines',modules or [self.dep('Rational')],'')

    def include(self,L,Q):
        return f'(space_le pairIndex (by decide : refines {self.label(L)} {self.label(Q)} = true))'

    def dimle(self,L,Q):
        return f'(by rw [dim_{self.label(Q)}, dim_{self.label(L)}])'

    def from_line(self,L,U,k,x,z):
        if len(U)==15:
            return f'exact rational_{self.label(U)} h hU'
        return f'exact {self.line_name(L,U,k)} h hL hU {z} {x} hnot'

    def plan_data(self,L,T):
        entries=self.branches(L,T)
        choices=lean_list(f'⟨{k},{self.label(Q)}⟩' for k,Q in entries)
        code=head_witnesses(to_partition(T),self.blocks,self.pair.ops)
        return choices,code

    def plan_proof(self,L,T,label):
        choices,code=self.plan_data(L,T)
        return [f'private def cases_{label} : List Branch := {choices}',
                f'private theorem cert_{label} : flagCheck {self.a} {self.label(T)} cases_{label} {code} = true := by decide +kernel','']

    def plan_start(self,L,T,label,hout):
        _,code=self.plan_data(L,T)
        return [f'  apply via_flag h.invariant {self.label(T)} {hout} cases_{label} {code} cert_{label}',
                '  intro b hb z hx hn hq',
                f'  simp only [cases_{label}, List.mem_cons, List.not_mem_nil, or_false] at hb',
                '  rcases hb with '+' | '.join('rfl' for _ in self.branches(L,T))]

    def subcase_source(self,L,T,k0):
        l,t=self.label(L),self.label(T)
        lab=l+'_'+t
        lines=self.plan_proof(L,T,lab)
        lines += [f'private theorem after_{lab} {{K : Type*}} [Field K] [CharP K 2] {{E : PairSpace K}} (h : PairConditions {self.a} E)',
                  f'    (hLE : pairPlane K {l} ≤ E) (hno : ¬ E ≤ pairPlane K {t}) (z₀ : Fin 4 → K)',
                  f'    (hx₀ : param (blocks {self.a} {k0}) z₀ ∈ E) (hn₀ : param (blocks {self.a} {k0}) z₀ ∉ pairPlane K {l})',
                  f'    (ht₀ : param (blocks {self.a} {k0}) z₀ ∈ pairPlane K {t}) : Fits E := by']
        lines+=self.plan_start(L,T,lab,'hno')
        for k,Q in self.branches(L,T):
            q=self.label(Q)
            U=ap.span((*T,*Q))
            u=self.label(U)
            body=[f'have hnotL := fun (hy : param (blocks {self.a} {k}) z ∈ pairPlane K {l}) => hn ({self.include(L,T)} hy)',
                  f'have hL : pairPlane K {q} ≤ E := fill {self.include(L,Q)} hLE {self.dimle(L,Q)} hq hx hnotL',
                  f'have hnot : param (blocks {self.a} {k0}) z₀ ∉ pairPlane K {q} := fun hbad =>',
                  f'  hn (fill {self.include(L,Q)} {self.include(L,T)} {self.dimle(L,Q)} hbad ht₀ hn₀ hq)',
                  f'have hU : E ≤ pairPlane K {u} := fill hL {self.include(Q,U)} (by rw [h.dim, dim_{q}])',
                  f'  hx₀ ({self.include(T,U)} ht₀) hnot', self.from_line(Q,U,k0,'hx₀','z₀')]
            lines.extend(indent_case(body,len(self.branches(L,T))))
        return lines+['']

    def flag_sources(self):
        prev=self.dep('Lines')
        for dim in range(14,7,-1):
            states=sorted((L for L,T in self.flags if L==T and len(L)==dim),key=self.label)
            lines=[]
            for L in states:
                l=self.label(L)
                branches=self.branches(L,L)
                for k,Q in branches:
                    if dim==13 and len(Q)>14: lines+=self.subcase_source(L,Q,k)
                lines+=self.plan_proof(L,L,l)
                lines += [f'theorem from_{l} {{K : Type*}} [Field K] [CharP K 2] {{E : PairSpace K}} (h : PairConditions {self.a} E)',
                          f'    (hLE : pairPlane K {l} ≤ E) : Fits E := by',
                          f'  have hno : ¬ E ≤ pairPlane K {l} := fun he => by',
                          f'    have hd := finrank_mono he; rw [h.dim, dim_{l}] at hd; omega']
                lines+=self.plan_start(L,L,l,'hno')
                for k,Q in branches:
                    q=self.label(Q)
                    if dim==14:
                        body=[f'have hU : E ≤ pairPlane K {q} := fill hLE {self.include(L,Q)}',
                              f'  (by rw [h.dim, dim_{l}]) hx hq hn']
                        if len(Q)==15:
                            body += [f'exact rational_{q} h hU']
                        else:
                            body += [f'exact {self.line_name(L,Q,k)} h hLE hU z hx hn']
                    elif len(Q)==dim+1:
                        body=[f'exact from_{q} h (fill {self.include(L,Q)} hLE {self.dimle(L,Q)} hq hx hn)']
                    else:
                        body=[f'by_cases hsub : E ≤ pairPlane K {q}',
                              f'· exact rational_{q} h hsub',
                              f'· exact after_{l}_{q} h hLE hsub z hx hn hq']
                    lines.extend(indent_case(body,len(branches)))
                lines.append('')
            lab=f'Flags{dim}'
            self.module(lab,[prev],'set_option maxRecDepth 30000\nset_option maxHeartbeats 7000000\n\n'+'\n'.join(lines))
            prev=self.dep(lab)
        l=self.label(self.seed)
        anchors=[]
        for h in range(8):
            anchors.append(next(i for i in range(64) if ap.plus(WEIGHTS[self.a][i//8],WEIGHTS[(self.a+1)%3][i%8])==ap.minus(WEIGHTS[(self.a+2)%3][h])))
        body=f'''private def anchors : Site → Fin 64 := {vector(anchors)}

theorem classification {{K : Type*}} [Field K] [CharP K 2] {{E : PairSpace K}} (h : PairConditions {self.a} E)
    (hs : ∀ t, (fun p => tensorCoordinates zornTensor (cycleCoord {self.a} p t)) ∈ E) : Fits E :=
  from_{l} h (seed_le {self.a} {l} anchors (by decide +kernel) dim_{l}.le E hs)
'''
        self.module('Classification',[prev],body)

    def write(self):
        self.visit(self.seed)
        self.spaces_source()
        self.path_sources()
        self.rational_sources()
        self.terminal_sources()
        self.flag_sources()


def indent_case(lines, count):
    if count==1:
        return ['  '+s for s in lines]
    return ['  · '+lines[0],*['    '+s for s in lines[1:]]]


def write_common(families):
    deps=['Certificate.'+key+'.Spaces' for key in MODES]
    summary=[]
    for i in range(6):
        for j in range(6):
            body=['set_option maxRecDepth 20000','set_option maxHeartbeats 5000000',
                  f'namespace Common{i}{j}', '']
            for k in range(6):
                inds=(i,j,k)
                P=[to_partition(f.final[v]) for f,v in zip(families,inds)]
                C=common_forest(P)
                d=len(set(C[0])-{512})
                assert d<=14
                family=vector(f'{name}.family {v}' for name,v in zip(MODES,inds))
                body += [f'private def c{k} : Paths 512 := {path_value(C)}',
                         f'theorem cut{k} {{K : Type*}} [Field K] : finrank K',
                         f'    (tripleIntersection (fun a => pairPlane K (({family} : Mode → PairPartition) a))) ≤ 14 := by',
                         f'  apply (finrank_mono (intersection_paths (K := K) {family} c{k} (by decide +kernel))).trans',
                         f'  rw [finrank_space tripleIndex c{k}.result (by decide +kernel)]',
                         '  decide','']
            body += [f'end Common{i}{j}']
            mod=f'Common/C{i}{j}'
            source(mod,deps,'\n'.join(body))
            summary.append('Certificate.Common.C'+str(i)+str(j))
    family=vector(name+'.family '+sym for name,sym in zip(MODES,'ijk'))
    body=['set_option maxHeartbeats 2000000', '',
          f'theorem common_bound {{K : Type*}} [Field K] (i j k : Fin 6) : finrank K',
          f'    (tripleIntersection (fun a => pairPlane K (({family} : Mode → PairPartition) a))) ≤ 14 := by',
          '  fin_cases i <;> fin_cases j <;> fin_cases k']
    body += [f'  · exact Common{i}{j}.cut{k}' for i,j,k in product(range(6), repeat=3)]
    source('Common/Bound',summary,'\n'.join(body))


def main():
    families=[ModeProof(i) for i in range(3)]
    for mode in families:
        mode.write()
    write_common(families)


if __name__=='__main__':
    main()
