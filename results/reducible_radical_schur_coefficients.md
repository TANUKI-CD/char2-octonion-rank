# Reducible radical obstruction by coefficient comparison

Take the twelve surviving labels of a reducible six-circuit and fix a nonzero null vector $x$ in the radical of the polar form on the three-dimensional annihilator $W$. Write $N$ for the octonion norm. If $w$ in $W$ is regular, the pencil at $x+s w$ has norm $s^2 N(w)$. Fix complementary bases once for the two rank-eight coefficient maps. In the notation of the Schur completion, let $P(s,w),Q(s,w),J(s,w)$ be the upper-right, lower-left and lower-right blocks of the completed slice. These blocks are affine in $s$, with constant terms independent of $w$ and linear coefficients in $w$.

Let $K(s,w)$ be the complementary block of the inverse. Its exceptional groups have zero contribution by the weighted orthogonality identity on each singular pencil. Thus $K$ is regular at zero. The expansion of each nonexceptional inverse weight shows that the second coefficient $K_2(w)$ is additive in $w$ in characteristic two.

Set $M(s,w)=s^2 N(w)K(s,w)^{-1}$. The inverse octonion slice formula and Schur complement give

\[
M(s,w)=s^2N(w)J(s,w)-Q(s,w)(L_{\bar x}+sL_{\bar w})P(s,w).
\]

Its constant term $R=-Q_0L_{\bar x}P_0$ is independent of $w$. Its linear term is

\[
M_1(w)=-Q_1(w)L_{\bar x}P_0-Q_0L_{\bar w}P_0-Q_0L_{\bar x}P_1(w).
\]

This uses all twelve labels in the full block matrix. The exceptional groups are cancelled in the inverse-diagonal comparison. Their contributions to the three displayed linear products remain part of $M_1$.

The identities $KM=MK=s^2N(w)I$ give $RK_0=0$ and $RK_1+M_1K_0=0$. The order-two equality in $KM$, multiplied by $R$ on the left, then gives

\[
R K_2(w) R-M_1(w)K_0M_1(w)=N(w)R.
\]

Polarization leaves the sum of two products through $K_0$, so $\operatorname{rank}R\leq 2\operatorname{rank}K_0$. The coefficient identities only need to be applied at three regular directions with nonzero polar pairing. In a hyperbolic frame $p,q,z$ for $N=ab$, take $w=p+q$ and $w'=t p+t^2q$ with $t\notin\{0,1\}$. The directions $w,w',w+w'$ are regular and the pairing is $t+t^2\ne0$.

## Determinant orders from columns

Write $m$ for the comparison size, $u=\operatorname{rank}K_0$ and $\ell=\operatorname{rank}R$. Over the power series ring, choose $\ell$ independent vectors $r_j$ spanning the image of $R$. The constant equation $K_0R=0$ puts them inside the kernel of $K_0$. Extend them to a basis of that kernel and then of the whole source. For each $r_j$ choose any constant preimage $v_j$ under $R$ and replace that basis column by $M(s,w)v_j$. The resulting matrix of columns is invertible over the power series ring because its constant matrix is the original basis.

The first $\ell$ changed columns become $s^2N(w)v_j$ after applying $K$. The other $m-u-\ell$ kernel columns are divisible by $s$ after applying $K$. Taking determinants gives $\operatorname{ord}_s\det K\ge m-u+\ell$. Swapping $K$ and $M$ gives the other inequality $\operatorname{ord}_s\det M\ge m-\ell+u$. The product determinant has order $2m$, so both inequalities are equalities. The argument also works over polynomial matrices after clearing any denominators that are units at zero.

For the reducible six-circuit, $m=4$ and $\operatorname{ord}_s\det K=8-k$, where $k$ is the number of exceptional labels. Consequently $u=\ell+k-4$. The two equations recover the rank bounds of the radical argument directly from coefficient identities and determinant divisibility. The fixed coefficient $R$ has the same rank as in the original completed-slice calculation. [Original radical argument](../proofs/six_circuit_radical_restrictions.pdf), [independent check](independent_analytic_audit.md#polarization-of-the-inverse-gale-numerator-at-a-reducible-radical)

## Clearing denominators at the polynomial level

Let $D(s)$ be the diagonal of twelve affine term weights. Write $d(s)$ for the product of the nonexceptional weights. Its value at zero is nonzero. Each exceptional weight is $s b_i$ with $b_i\ne0$ at a regular direction. A diagonal polynomial numerator for the inverse of $D$ has entry $s\prod_{j\ne i}D_j(s)$ over the nonexceptional indices when $i$ is nonexceptional, and $d(s)b_i^{-1}$ when $i$ is exceptional. Multiplying the two diagonal matrices in either order gives $sd(s)I$.

In the fixed completed bases, denote the resulting full inverse numerator by $E(s)$. The two polynomial products of the completed slice and $E(s)$ equal $sd(s)I$. The exceptional contributions to the lower-right block cancel, so that block is $sG(s)$ with $G(s)=d(s)K(s)$. The upper-right block equation in the first product is $L E_{12}+P E_{22}=0$. Multiply it by $L_{\bar x}+sL_{\bar w}$ on the left, then combine it with the lower-right block equation. Cancelling the common factor $s$ gives $MG=s^2N(w)d(s)I$. The other product gives $GM=s^2N(w)d(s)I$.

For $\det M$, multiply the completed slice matrix on the right by the block-triangular matrix with diagonal blocks $I_8,s^2N(w)I_4$ and upper-right block $-(L_{\bar x}+sL_{\bar w})P$. Its product is block lower triangular with diagonal blocks $L,M$. The completed slice determinant has order $k$ from the term diagonal. The order of $\det L$ is eight, from the complementary polynomial product of the slice and its conjugate. Their constant ranks are both four. It follows that $\det M$ has order $k$, and therefore $\det G$ has order $8-k$.

The coefficient identities for $G$ have the additional unit $d(s)$ on the scalar right-hand side. If $K_j$ and $d_j$ denote coefficients, then $G_2=d_0K_2+d_1K_1+d_2K_0$. In the sandwich $R G_2 R$, the last two terms vanish by $K_0R=0$ and $RK_1=-M_1K_0$. The coefficient $d_0$ is a fixed nonzero scalar for all directions. Thus the polarization proof works with $G$ directly once the three coefficients of the cleared inverse weights have been identified.

## The threshold from two opposing rank bounds

Let $d_B,d_C$ be the opposing nullities on the labels active at the radical. The image of conjugate left multiplication at the radical is its four-dimensional slice kernel. On that kernel, the lower-left completion block kills the input annihilator of dimension $d_B$. Hence $\ell+d_B\le 4$.

The upper-right block has image in the span of the active output factors, of dimension $8-d_C$. The four-dimensional image of the radical slice lies in that span and is killed by conjugate left multiplication. Hence $\ell+d_C\le 4$.

Sylvester's inequality gives $k\le d_B+d_C$. Adding the two rank bounds gives $2\ell+k\le8$. The order relation gives $2u\le k$ and the polarization inequality gives $4-k\le u$. Consequently $k\ge3$. If $k=3$, then $u=1$ and $\ell=2$. Lean proves this threshold using the two separate bounds. The stronger identification with the scalar pairing is useful in the remaining support cases. [Lean opposing rank bounds](../lean/semantics/RadicalOpposingRankBounds.md), [Lean threshold](../lean/semantics/ReducibleRadicalThreshold.md)
