# Working arguments for a twelve-term smooth conic

These are written arguments for the smooth six-circuit proof. The currently checked graph and conic-root theorems still take their geometric inputs as hypotheses.

## Simple roots and the Gale rank sum

Work in characteristic two. On an exact twelve-term restriction to a smooth conic three-space, fix spin frames in the second input and output. Write the slice along an affine chart of the conic as $T(t)=CD(t)B$, where the summand coordinate space is $V=F^{12}$, $B:F^8\to V$ is the input evaluation map, $C:V\to F^8$ is the output column map, and $D(t)$ is diagonal with the first-factor evaluations at the parameter $t$. An invertible slice on the three-space makes $B$ injective and $C$ surjective. Thus $\dim\ker C=4$. Every conic slice has rank four.

At a point $t=a$, let $J$ be the indices where the diagonal of $D(a)$ is zero. Suppose those roots are simple. Write $D_0=D(a)$ and let $D_1$ be the coefficient of $t-a$ in $D(t)$. Let $I:F^J\to V$ be extension by zero and $P:V\to F^J$ coordinate projection. Then $P I=1$, $\ker D_0=\operatorname{im} I$, $P D_0=0$, and $D_1I=I\Delta$ for an invertible diagonal $\Delta$. Set

$$
K=\ker(CD_0 B),\qquad U=I^{-1}(\operatorname{im} B),\qquad F_J=P(\ker C).
$$

The spin chart $t^2p+q+tz$ has slice $(u,v)\mapsto(t^2u+tv,tu+v)$. At $t=a$ its kernel is $v=au$ and its image is the space of pairs $(aw,w)$. Its first derivative sends $(u,v)$ to $(v,u)$, hence sends the kernel to the image. At infinity use the chart $p+t^2q+tz$ with $t=0$, which interchanges the two blocks. It follows in the original second-input and output coordinates that

$$
CD_1 B(K)\ \subseteq\ \operatorname{im}(CD_0 B).
$$

If $u\in U$, take $x$ with $Bx=Iu$. Then $x\in K$. The derivative inclusion gives $x'$ with $CI\Delta u=CD_0 Bx'$. Therefore $I\Delta u-D_0 Bx'\in\ker C$. Applying $P$ gives $\Delta u\in F_J$.

On $K$, the image of $D_0 B$ lies in $\ker C\cap\ker P$. Its kernel is the space of $x$ with $Bx\in\operatorname{im} I$, which is isomorphic to $U$ by injectivity of $B$. Thus

$$
4-\dim U
=\dim D_0 B(K)
\le \dim(\ker C\cap\ker P)
=4-\dim F_J.
$$

Invertibility of $\Delta$ and $\Delta U\subseteq F_J$ give the reverse dimension inequality. Thus $F_J=\Delta U$, and $D_0 B(K)=\ker C\cap\ker P$.

Let $G_J=P((\operatorname{im} B)^\perp)$ for the coordinate dot pairing. Since $g\cdot Iu=Pg\cdot u$, double annihilation gives $U=G_J^\perp$. Consequently

$$
\dim F_J+\dim G_J=|J|,
\qquad
(Pg)\cdot\Delta^{-1}(Pf)=0
\quad\bigl(f\in\ker C,\ g\in(\operatorname{im} B)^\perp\bigr).
$$

These dimensions are the ranks of the two Gale row families on $J$. In bases of the relation spaces, the weighted pairing is the simple-pole coefficient of $G^{\mathsf T}D(t)^{-1}F$ at $a$. The inverse weight is $\Delta^{-1}$. This proves the rank sum and residue at simple roots with twelve terms. A higher-order vanishing weight would make $\Delta$ singular, and the argument also uses the equality of the two ambient kernel dimensions four. [Written local identity and its simple-root specialization](../proofs/smooth_deletion_and_collisions.tex#L245), [checked comparison away from roots](../lean/OctonionRank/LowerBound/GaleCompression.lean)

## Existence of a degree-four vertex

Assume the setting of the revised smooth six-circuit proof. The three-space $W$ is smooth, and exactly six positions $E$ outside the twelve local labels vanish on $W$. The local conic roots are simple. The allowed degrees are two, three, four and eight. The established conic theorem gives degree at least four. Assume there is no degree-four vertex, so at least one degree-eight vertex exists. A degree-eight vertex corresponds to a short, with four active local positions. Distinct shorts on this conic have disjoint supports by the two-input restriction bound.

If there are at least three short vertices, their supports partition the twelve local positions. Each local first form vanishes at the other two short conic points. The two distinct zeros determine its conic quadratic up to a scalar, so there are at most three projective first-factor directions. The previously proved three-direction exclusion rules this out. [Three-direction exclusion](../proofs/three_direction_conic_obstruction.tex)

### One short

Take the sole short to be $p$ in the spin frame

$$
L(s,t,r)=
\begin{pmatrix}sI&rI\\rI&tI\end{pmatrix},
\qquad (s,t,r)=(\tau^2,1,\tau)
$$

on the finite chart. Its four active labels $A$ give the four coordinate projectors in the upper block, in a copy basis chosen using that short slice. Indeed their four dyads have row and column spaces contained in the upper block because their sum has rank four with exactly four positions. After absorbing the weights at $p$, their upper output basis and upper input covectors are dual. Their weights are $s+\gamma_i t+\delta_i r$ with $i\in A$. Let $\Gamma,\Delta_A$ denote the diagonal copy matrices with entries $\gamma_i,\delta_i$, respectively.

The other eight local labels $J$ vanish at $p$ and have weights $\alpha_jt+\beta_jr$. Write their opposing factors as $C_J,B_J$. Evaluating at $z=(0,0,1)$ and $q=(0,1,0)$ and subtracting the $A$ contributions gives, in characteristic two,

$$
H=C_J\operatorname{diag}(\beta_j)B_J
=\begin{pmatrix}\Delta_A&I\\I&0\end{pmatrix},
\qquad
M=C_J\operatorname{diag}(\alpha_j)B_J
=\begin{pmatrix}\Gamma&0\\0&I\end{pmatrix}.
$$

The map $H$ is invertible, so $C_J,B_J$ are invertible and all $\beta_j$ are nonzero. The endomorphism

$$
MH^{-1}
=C_J\operatorname{diag}(\alpha_j/\beta_j) C_J^{-1}
=\begin{pmatrix}0&\Gamma\\I&\Delta_A\end{pmatrix}
$$

splits into four two-dimensional spin-copy operators. The characteristic polynomial on copy $i$ is $\tau^2+\delta_i\tau+\gamma_i$, the conic evaluation of the corresponding $A$ label. Each $J$ label has one finite root $\alpha_j/\beta_j$. Thus its finite-root multiplicity in $J$ equals its multiplicity among the $A$ quadratics. Since those quadratics have simple roots, the degree at each finite root is twice the number of $A$ quadratics vanishing there.

With exactly one octic vertex and no quartic vertex, all finite vertices therefore have degree two. All eight eigenvalues in the diagonal model are distinct. Each column of $C_J$ then lies in the single spin-copy plane of its eigenvalue, with two such columns spanning each plane. The formula $B_J=\operatorname{diag}(\beta_j)^{-1}C_J^{-1}H$ makes the corresponding input rows supported in the same copies, since $H$ preserves those copies. Each copy has its one $A$ label and two $J$ labels, so its three dyads span exactly the space of symmetric two-by-two spin matrices: every symmetric spin slice on that copy is reconstructed by the three dyads and the space has dimension three.

This is the four-copy symmetric local span already excluded by the full slice join argument. Its hypotheses are the local span in this form and the omitted rank-five coefficient span. They hold here. The full block frame may be taken with the chosen $p,q$ on the spin axes: a spin congruence sends their two rank-one spin directions to the axes, maintains scalar diagonal blocks in the full slice space, and sends the common off-diagonal operator to a nonzero multiple plus a scalar identity. Changing the common copy basis preserves the alternating-pairing formulation of that join obstruction. [Full four-copy join obstruction](../proofs/twelve_term_conic_obstruction.tex#L233), [spin congruence for the full block form](../proofs/three_direction_conic_obstruction.tex#L123)

### Two shorts

Take the two short vertices as the spin axes $p,q$. Their disjoint supports are $A,B$ with four labels each, leaving four bridge labels $C$ with both endpoints at $p,q$. The two short slices give diagonal operators on their respective copy bases. The off-diagonal identity at $z$ gives the invertible bridge graph $v=Du$ on the common second kernel of the bridge evaluations, with $D$ diagonal in the $A$ basis and $D^{-1}$ diagonal in the $B$ basis. These follow directly from the diagonal-block cancellations. In the finite chart, a nonzero eigenvalue $d$ of multiplicity $m$ contributes a root of degree $2m$: its $m$ factors $s+dr$ on $A$ and its $m$ factors $t+d^{-1}r$ on $B$. The absence of any additional octic and any quartic gives four distinct eigenvalues, each simple. [Two-short matrix calculation](../proofs/smooth_six_circuit_two_short_roots.tex#L185), [checked bridge factorization](../lean/OctonionRank/LowerBound/SpinBridge.lean#L25)

For each eigenvalue $d$, pick a nonzero $u$ in its eigenline and take the second input with spin coordinates $(u,du)$. It kills the bridge labels and has exactly one nonzero evaluation in each short support by the two diagonal bases and simple eigenvalue. It is null because it lies in the kernel of multiplication by the nonzero conic input $(d^2,1,d)$. It can use only the two indicated local positions and the six omitted positions, so its activity is at most eight. Activity eight would force first-factor rank at least seven: all six circuit positions and the two short positions would occur, any five circuit positions are independent, and evaluation at $p,q$ makes the two short factors independent modulo them. This contradicts the opposing-rank-six condition for an eight-active null slice. Nonzero inputs use at least four positions, and activities five through seven are excluded. The four eigenlines therefore give four projectively distinct short inputs in the second mode. Their supports must be pairwise disjoint and would use sixteen positions altogether. Their union lies in $E\cup A\cup B$, which has fourteen positions. This contradiction completes the degree-four existence argument. [Eight-active ranks](../lean/OctonionRank/LowerBound/EightLabelSlices.lean#L129), [same-mode disjointness](../lean/OctonionRank/LowerBound/SubspaceSupport.lean), [independence from short endpoint evaluations](../lean/OctonionRank/LowerBound/SmoothConicSupports.lean#L107)
