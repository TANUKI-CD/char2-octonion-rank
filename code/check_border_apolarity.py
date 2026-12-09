"""Exact characteristic-two border-apolarity calculation for the Zorn tensor.

Rows are bit vectors over F2. Extension to the algebraic closure, including
nonbinary lines in multiplicity spaces, is justified in proofs/border_apolarity.tex.
"""
from collections import Counter
from itertools import combinations, product

from check_binary_witness import zorn

INDEX = range(8)
PAIRS = {pair: i for i, pair in enumerate(combinations(INDEX, 2))}
VECTOR = [tuple(2 * sign * int(i == j) for j in range(4))
          for i in range(4) for sign in (1, -1)]
ODD = [s for s in range(16) if s.bit_count() % 2]
EVEN = [s for s in range(16) if not s.bit_count() % 2]


def spin(s):
    return tuple(1 if (s >> i) & 1 else -1 for i in range(4))


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def minus(x):
    return tuple(-a for a in x)


WEIGHTS = [VECTOR, list(map(spin, ODD)), [minus(spin(s)) for s in EVEN]]
ROOTS = [tuple(2 * int(k == i) + 2 * sign * int(k == j) for k in range(4))
         for i, j, sign in ((0, 1, -1), (1, 2, -1), (2, 3, -1), (2, 3, 1))]


def bits(v):
    while v:
        bit = v & -v
        yield bit.bit_length() - 1
        v ^= bit


def linear_combination(rows, coeffs):
    v = 0
    for i in bits(coeffs):
        v ^= rows[i]
    return v


def reduce_row(basis, v):
    for row in basis:
        if v & (1 << (row.bit_length() - 1)):
            v ^= row
    return v


def extend(basis, v):
    v = reduce_row(basis, v)
    if not v:
        return basis
    pivot = 1 << (v.bit_length() - 1)
    return tuple(sorted([x ^ v if x & pivot else x for x in basis] + [v], reverse=True))


def span(rows):
    basis = ()
    for v in rows:
        basis = extend(basis, v)
    return basis


def intersection(left, right):
    # Carry the original row through elimination modulo right.
    pivots = {}
    common = []
    for x in left:
        v = reduce_row(right, x)
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v, x
                break
            w, y = pivots[p]
            v ^= w
            x ^= y
        else:
            common.append(x)
    return span(common)


def raises(weights, root):
    return [weights.index(plus(w, root)) if plus(w, root) in weights else None for w in weights]


def tensor_index(indices):
    i, j, k = indices
    return 64*i + 8*j + k


def verify_action():
    tensor = sum(1 << tensor_index((i,j,k)) for i,j,k in product(INDEX, repeat=3)
                 if plus(WEIGHTS[0][i], WEIGHTS[1][j]) == minus(WEIGHTS[2][k]))
    unit = [[int(i == j) for j in INDEX] for i in INDEX]
    a = [0, 2, 4, 6, 3, 5, 7, 1]
    b = [ODD.index(s) for s in (14, 2, 4, 8, 13, 11, 7, 1)]
    c = [EVEN.index(s) for s in (15, 3, 5, 9, 12, 10, 6, 0)]
    for i,j,k in product(INDEX, repeat=3):
        assert (tensor >> tensor_index((a[i], b[j], c[k]))) & 1 == zorn(unit[i], unit[j])[k] % 2
    for root in ROOTS:
        maps = [raises(w,root) for w in WEIGHTS]
        powers = [0]*4
        for z in bits(tensor):
            src = (z//64, z//8 % 8, z%8)
            for mask in range(8):
                dst = [m[x] if mask >> j & 1 else x for j,(m,x) in enumerate(zip(maps,src))]
                if None not in dst:
                    powers[mask.bit_count()] ^= 1 << tensor_index(dst)
        assert powers == [tensor, 0, 0, 0]
    return tensor


class Pair:
    def __init__(self, n, weights=WEIGHTS):
        u,v,w = (weights[(n+i)%3] for i in range(3))
        self.blocks = {}
        for i,j in product(INDEX, repeat=2):
            self.blocks.setdefault(plus(u[i], v[j]), []).append(8*i+j)
        self.slices = span(sum(1 << i for i in self.blocks[minus(k)]) for k in w)
        self.ops = []
        for root in ROOTS:
            p,q = raises(u,root),raises(v,root)
            first,second = [],[]
            for i,j in product(INDEX,repeat=2):
                x = 0 if p[i] is None else 1 << (8*p[i]+j)
                y = 0 if q[j] is None else 1 << (8*i+q[j])
                first.append(x ^ y)
                second.append(0 if None in (p[i],q[j]) else 1 << (8*p[i]+q[j]))
            self.ops.extend((first,second))
        assert len(self.slices) == 8 and self.stable(self.slices)

    def stable(self, E):
        return all(not reduce_row(E,linear_combination(op,v)) for op in self.ops for v in E)

    def heads(self, E):
        # Solve binary linear equations weight by weight in the quotient.
        for weight, block in self.blocks.items():
            coords = [1 << i for i in block]
            heads = []
            for mask in range(1,1 << len(block)):
                x = reduce_row(E,linear_combination(coords,mask))
                if x and all(not reduce_row(E,linear_combination(op,x)) for op in self.ops):
                    heads.append(x)
            if heads:
                yield weight,span(heads)

    def charts(self, r):
        level = {self.slices}
        for _ in range(5):
            nxt = set()
            for E in level:
                for _,H in self.heads(E):
                    assert len(H) == 1
                    nxt.add(extend(E,H[0]))
            level = nxt
        for E in level:
            for u,H in self.heads(E):
                if r == 14:
                    yield E,H
                    continue
                assert r == 15 and len(H) <= 2
                big = span((*E,*H))
                if len(H) == 2:
                    yield big,()
                for v,G in self.heads(big):
                    if u == v:
                        continue
                    if len(H) == 1:
                        yield big,G
                    else:
                        assert len(G) == 1
                        # Enlarge the upper line to its whole rational envelope
                        # before finding the lower line. This gives a superset.
                        yield extend(E,G[0]),H


def wedge(v, h, swap):
    out = 0
    for z in bits(v):
        i,j = divmod(z,8)
        if swap:
            i,j = j,i
        if i != h:
            out ^= 1 << (8*PAIRS[tuple(sorted((i,h)))]+j)
    return out


def envelopes(G):
    # Every geometric line has a smallest F2-defined linear envelope.
    spaces = {()}
    for m in range(1,1 << len(G)):
        v = linear_combination(G,m)
        spaces |= {extend(U,v) for U in spaces}
    return spaces - {()}


def candidates(pair, r):
    result = set()
    geometric_survivors = 0
    for E,G in pair.charts(r):
        assert len(E) + int(bool(G)) == r
        images = [span(wedge(v,h,s) for v in E for h in INDEX) for s in (False,True)]
        for U in (envelopes(G) if G else [()]):
            for s,D in enumerate(images):
                kernel = 8*len(E)-len(D)
                if U:
                    kernel += sum(all(not reduce_row(D,wedge(v,h,s)) for v in U) for h in INDEX)
                if kernel < r:
                    break
            else:
                if len(U)>1:
                    geometric_survivors += 1
                else:
                    X = span((*E,*U))
                    if pair.stable(X):
                        result.add(X)
    assert geometric_survivors == 0
    return sorted(result)


def extended(E,n):
    rows = []
    for v,h in product(E,INDEX):
        dst = 0
        for z in bits(v):
            i,j = divmod(z,8)
            indices = [(i,j,h), (h,i,j), (j,h,i)][n]
            dst ^= 1 << tensor_index(indices)
        rows.append(dst)
    return span(rows)


def main():
    tensor = verify_action()
    families = []
    for n in range(3):
        pair = Pair(n)
        assert not candidates(pair,14)
        F = candidates(pair,15)
        assert len(F) == 6
        spaces = [extended(E,n) for E in F]
        assert all(not reduce_row(X,tensor) for X in spaces)
        families.append(spaces)
    dims = Counter()
    for A,B in product(*families[:2]):
        AB = intersection(A,B)
        for C in families[2]:
            dims[len(intersection(AB,C))] += 1
    assert dims == {11:135, 12:69, 13:6, 14:6}
    print('Dimension 14: no pair subspace passes both prolongation tests.')
    print('Dimension 15: six subspaces per pair. Triple intersection dimensions:',dict(sorted(dims.items())))


if __name__ == '__main__':
    main()
