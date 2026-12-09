# Graded dimension bounds for singular three-space pole arrangements

The degree and base-length estimates in the eleven-label singular three-space argument can be replaced by estimates on finite-dimensional spaces of homogeneous polynomials. The same method gives the mixed twelve-label estimates. Only a residue injection is needed in three variables. The local binomial charges follow by interpolating finite jets, without assigning a scheme length to the common zeros. The binary calculation on a test line gives the individual pointwise order bounds. [Eleven-label degree and length calculation](../proofs/singular_three_space_gale_poles.tex#L214), [mixed twelve-label calculation](../proofs/singular_six_circuit_supports.tex#L232)

## Algebraic setup and orientation

Work over an infinite field $k$, in the characteristic-two application. Use $R=k[X_0,X_1,X_2]$ and write $R_n$ for its degree-$n$ part. The geometric setup supplies

- A set of $r$ local labels with nonzero homogeneous linear weights $\alpha_i$.
- Constant full-rank maps $B:k^b\hookrightarrow k^r$ and $C:k^r\twoheadrightarrow k^c$, with $b,c\in\{7,8\}$ and $b+c=r+3$.
- The diagonal $D=\operatorname{diag}(\alpha_i)$ and the actual slice $L=CDB$. In constant coordinates the slice has a scalar pairing in three coordinates, an exterior product in three coordinates, and multiplication of a three-vector by one scalar. There are $b-7$ extra zero input coordinates and $c-7$ extra zero output coordinates.
- Matrices $G,F$ whose columns are bases of $\ker B^{\mathsf T},\ker C$. Thus $\ker G^{\mathsf T}=\operatorname{im}B$. Over the fraction field, multiplication by $DB$ identifies $\ker L$ with $\ker K$ through the column basis $F$. The space $\ker L$ has dimension $b-4$ and $K$ has domain of dimension $r-c=b-3$. Therefore $K=G^{\mathsf T}D^{-1}F$ has generic rank one. Its right argument indexes the relation space $\ker C$.

Write $p$ for the number of simple pole lines. After multiplication by the product of the pole forms, the written factorization is
\[
K=\frac{f g^{\mathsf T}}{\prod_{J\ {\rm pole}}\ell_J}
\]
with primitive homogeneous vectors $f,g$ of degrees $d_f,d_g$ and $d_f+d_g=p-1$. Primitive means that the coordinates have no nonconstant common factor. The three-variable bound below uses this degree-sum identity and that the group rank sum is $|J|+1$ at a pole and $|J|$ at a nonpole. These are the preceding inputs in the written argument. The last section gives a way to derive them from a binary calculation as well.

On the $g$ side let $\epsilon=b-7$. The coordinates of $g$ index $\ker C$, of dimension $q=r-c=4+\epsilon$. For each group $J$ of proportional weights, write $\alpha_i=\lambda_i\ell_J$ with $\lambda_i\ne0$ for $i\in J$. Put
\[
A_{G,J}=\operatorname{im}B\cap k^J,\qquad
a_{G,J}=\dim_k A_{G,J}=|J|-\operatorname{rank}G_J,\qquad
a_G=\sum_J a_{G,J}.
\]
Here $k^J$ is embedded in $k^r$ by zero extension. The transpose uses $C^{\mathsf T}$ as its input map, $B^{\mathsf T}$ as its output map, and interchanges $f,g$ and $F,G$. Its parameter is $c-7$. In particular the $g$ degree is controlled by the rank of $B$, even though the coordinates of $g$ are indexed by $\ker C$.

## Degree pieces and the residue injection

For $n\ge2$ define the two degree-$n$ spaces on the $g$ side by
\[
S_n=\{\eta\in R_n^q:g^{\mathsf T}\eta=0\},
\qquad
E_n=\{DBv:v\in R_{n-1}^{\,b},\ Lv=0\}.
\]
We identify $S_n$ with its image under the constant map $F$ in $R_n^r$. Write $u=F\eta$ in this model. Over the fraction field, $u\in S_n$ is equivalent to $Cu=0$ and $G^{\mathsf T}D^{-1}u=0$. The latter equivalence uses the nonzero column $f$ in the rank-one factorization. In particular $E_n\subseteq S_n$ in term coordinates.

For one group $J$ the residue map on $S_n$ sends $u$ to the reduction of its zero-extended coordinates $\lambda_i^{-1}u_i$ on $J$ modulo $\ell_J$. Multiply $G^{\mathsf T}D^{-1}u=0$ by the product of all distinct $\ell_J$ and reduce modulo $\ell_J$. Every other group contribution vanishes. The product of the other forms is nonzero in the polynomial domain $R/(\ell_J)$ and hence cancels. The reduced residue therefore belongs to
\[
A_{G,J}\otimes_k (R/(\ell_J))_n .
\]
One can check this last membership coefficient by coefficient after choosing a basis of the homogeneous degree piece of the line ring. The residue vanishes in every group exactly when $D^{-1}u$ has polynomial coordinates of degree $n-1$. In that case $G^{\mathsf T}D^{-1}u=0$ says that the polynomial coordinates lie in the constant image of $B$. A fixed linear inverse on $\operatorname{im}B$ gives $v\in R_{n-1}^{\,b}$ with $DBv=u$, and $Cu=0$ gives $Lv=0$. Thus the joint residue map has exactly $E_n$ as its kernel. Each line ring has degree-$n$ dimension $n+1$, by a linear change taking $\ell_J$ to one variable. Rank-nullity yields
\[
\dim S_n\le\dim E_n+a_G(n+1).
\tag{1}
\]
No assertion about the cokernel of the residue map is needed for this inequality.

Write $H(n)=\binom{n+2}{2}$, the monomial count in $R_n$. On the scalar block, multiplication against $(X_0,X_1,X_2)$ is onto $R_n$ from $R_{n-1}^3$, since every degree-$n$ monomial is divisible by a variable. Its kernel has dimension $3H(n-1)-H(n)$. On the exterior block, the kernel consists of multiples of $(X_0,X_1,X_2)$ by a form in $R_{n-2}$. For instance, the equation $X_0 v_1=X_1 v_0$ forces $v_0$ divisible by $X_0$ by reducing modulo $X_0$ in a polynomial domain. The other equations then give all three coordinates as the same multiple. The vector times scalar block is injective. The extra zero input coordinates add $\epsilon H(n-1)$. Because $DB$ is injective over the polynomial ring, the resulting dimension is
\[
\begin{aligned}
\dim E_n
 &=3H(n-1)-H(n)+H(n-2)+\epsilon H(n-1)\\
 &=(q-1)H(n)-(5+\epsilon)n-(4+\epsilon),\qquad n\ge2 .
\end{aligned}
\tag{2}
\]
Transposition interchanges the scalar and vector blocks and transposes the exterior block. The exterior kernel calculation is unchanged, up to constant coordinate changes. It adds $c-7$ zero input coordinates for the other side.

## Exact degrees and the common upper bound

For $d=d_g$ let $J_g(n)$ be the image of the degree map $R_n^q\to R_{n+d}$, $\eta\mapsto g^{\mathsf T}\eta$. Equivalently it is the degree-$n+d$ part of the ideal of the homogeneous coordinates of $g$. Define the finite-dimensional quotient number
\[
h_g(n)=\dim_k\bigl(R_{n+d}/J_g(n)\bigr).
\]
This definition only uses a linear quotient in one degree. Since $\dim S_n=qH(n)-H(n+d)+h_g(n)$, (1) and (2) give
\[
\begin{aligned}
0\le h_g(n)
 &\le H(n+d)-H(n)+(a_G-5-\epsilon)n+a_G-4-\epsilon\\
 &=(d+a_G-5-\epsilon)n+\frac{d(d+3)}2+a_G-4-\epsilon .
\end{aligned}
\tag{3}
\]
All subtractions in this displayed arithmetic are in the integers. A negative coefficient of $n$ is impossible because the inequality holds for every $n\ge2$. Hence $d_g+a_G\ge5+(b-7)$. Repeating it for the transpose gives $d_f+a_F\ge5+(c-7)$.

For each group $a_{G,J}+a_{F,J}=|J|-\delta_J$, with $\delta_J=1$ for a pole and $0$ otherwise. Thus $a_G+a_F=r-p$. The sum of the two degree inequalities is exactly tight:
\[
d_g+d_f+a_G+a_F=(p-1)+(r-p)=r-1
  =10+(b-7)+(c-7).
\]
Each inequality is therefore equality. Substituting into (3) yields, for every $n\ge2$,
\[
h_g(n)\le\frac{d_g(d_g+1)+2}{2},
\qquad
h_f(n)\le\frac{d_f(d_f+1)+2}{2}.
\tag{4}
\]
In particular:

- For $r=11$ and $(b,c)=(7,7)$ the degrees are $d_g=5-a_G$ and $d_f=5-a_F$.
- For $r=12$ and $(b,c)=(7,8)$ the degrees are $d_g=5-a_G$ and $d_f=6-a_F$. In the short missing-input subcase of the mixed argument, $a_G$ is the number of double groups and $a_F=0$. The roles reverse for $(8,7)$.

The degree-sum argument is what replaces the finite-cokernel calculation on the sum of the line sheaves. It also makes unnecessary any eventual constancy statement for the ternary quotient number.

## Local charges by elementary interpolation

Let $X$ be any finite set of comparison points, such as all pole intersections, and let $s_g(x)$ be the minimum order of the coordinates of $g$ in affine coordinates at $x$. Choose a single affine chart through $X$ and affine coordinates $u,v$ such that $u_x$ is different for distinct points. Both choices exclude only finitely many hyperplanes of possible linear forms over an infinite field. Ignore points of order zero. Put $\mathfrak m_x=(u-u_x,v-v_x)$. The dehomogenized coordinates of $g$ vanish in each prescribed jet space
\[
J_x=k[u,v]/\mathfrak m_x^{s_g(x)},\qquad
\dim J_x=\binom{s_g(x)+1}{2}.
\]
The dimension follows by the monomial basis in $u-u_x,v-v_x$ with total degree less than $s_g(x)$. Thus the linear map from $R_{n+d_g}$ to the direct sum of these jets annihilates $J_g(n)$.

Surjectivity in every sufficiently large degree has a direct construction. For $x$ with $s_x=s_g(x)>0$ define
\[
r_x(u)=\prod_{\substack{y\in X,\ y\ne x\\s_y>0}}
  \left(\frac{u-u_y}{u_x-u_y}\right)^{s_y},
\qquad
e_x(u)=r_x(u)\sum_{j=0}^{s_x-1}(1-r_x(u))^j.
\]
Then $e_x=1-(1-r_x)^{s_x}$ is one in the $x$ jet and zero in every other jet, since it is a multiple of $r_x$. Multiply by each local basis monomial and homogenize these finitely many polynomials to the same degree $n+d_g$. They give preimages of the coordinate basis of the direct sum. Consequently
\[
\sum_{x\in X}\binom{s_g(x)+1}{2}\le h_g(n)
    \le \frac{d_g(d_g+1)+2}{2}.
\tag{5}
\]
The same argument applies independently to $f$. This is precisely the bound on the sum of local charges used in the incidence arguments. It needs only that each coordinate has the stated order at the chosen points. In particular it does not assert that each local ideal is a pure power of the maximal ideal, or that its colength equals this binomial. The bound works for any finite set of points, including prescribed base points in addition to the pole intersections.

## Binary test lines and individual orders

Fix a point $x$ and let $I$ be the union of the groups whose lines pass through $x$. Let $m=|I|$ and $p_x$ be the number of pole lines through it. Choose a projective test line $M$ through $x$ with the following properties.

1. It is different from every factor line and contains no other crossing of distinct factor lines. There are finitely many forbidden directions. Thus all restricted groups are distinct except the groups in $I$, which now form a single group of proportional binary weights. All their weights have a simple zero at $x$ on $M$.
2. To compare exact planar order with exact line order, its tangent direction avoids the zeros of the lowest nonzero homogeneous initial form of one minimum-order coordinate of each of $g,f$ at $x$. Each initial form excludes finitely many directions on the projective line of directions. The minimum order of the restricted coordinate vector at $x$ is then exactly the planar order $s_g(x)$ or $s_f(x)$.
3. If one uses the written exact local-order theorem for $K$, choose the test line within the generic transverse directions where that theorem applies. The order theorem and the preceding two conditions can be imposed together over an infinite field.

Restrict to $k[S,T]$ and divide the restricted row vector by its homogeneous gcd. It is not identically zero, since that would make the test line a common factor of the original primitive vector. Write $\nu_g$ for the gcd degree, and $d'_g=d_g-\nu_g$. The same notation applies to $f$. Restricting and then removing the scalar factor preserves the generic kernel of the Gale comparison on the test line. The merged group's residue calculation allows weights $\lambda_i\ell$ with distinct constants $\lambda_i$, exactly as in (1).

The binary homogeneous piece has dimension $n+1$. After a constant change of variables and first coordinates, the scalar and exterior blocks on the test line use $(S,T,0)$. The scalar block is still onto. The exterior kernel is still a multiple of that vector because the first two nonzero coordinates are coprime and the third cross equation kills the third input coordinate. For $n\ge2$ its contribution is $n-1$ and the scalar kernel contributes $2n-1$. Thus
\[
\dim E'_n=(3+\epsilon)n-2=(q-1)(n+1)-(5+\epsilon).
\]
Each group residue target now contributes $a$ rather than $a(n+1)$, because a one-variable homogeneous piece has dimension one. Denote the sum of defects of the resulting binary groups by $a'_G$. Repeating the upper-bound argument gives a nonnegative quotient number at most
\[
d'_g+a'_G-(5+\epsilon).
\]
The difference of residue defects comes entirely from the coalescing groups at $x$:
\[
a'_G-a_G
=m-\operatorname{rank}G_I-\sum_{J\ni x}(|J|-\operatorname{rank}G_J)
=\sum_{J\ni x}\operatorname{rank}G_J-\operatorname{rank}G_I .
\]
Using $d_g+a_G=5+\epsilon$ gives the pointwise bound
\[
s_g(x)\le \nu_g\le a'_G-a_G .
\tag{6}
\]
The first inequality follows from restriction to the test line and requires no exact-order choice. With the exact-order choice and the written local-order theorem,
\[
s_g(x)+s_f(x)-p_x=m-\operatorname{rank}G_I-\operatorname{rank}F_I .
\]
Here $p_x$ is the order of the cleared pole product on the test line, and the order of the outer product is the sum of the two minimum entry orders. The right side plus $p_x$ equals $(a'_G-a_G)+(a'_F-a_F)$ by the group rank sums. Both inequalities (6) are therefore equalities. Sylvester now gives $s_g(x)+s_f(x)\ge p_x-1$, also when a nonpole line meets the pole intersection. No finite-base-locus assertion is needed for this version. It allows extra zeros on a proposed test line because $\nu_g$ includes all common factors of the binary restriction. [Written local order and pointwise formulas](../proofs/singular_three_space_gale_poles.tex#L163), [mixed pointwise calculation](../proofs/singular_six_circuit_supports.tex#L265)

## Optional route to exact binary degrees without Smith normal form

On the binary line the residue comparison can be made an equality in high degree by elementary lifting. This is a possible replacement for the exact local-order premise if formalizing the Smith calculation proves more costly.

Choose one affine coordinate $t$ on the test line containing all the factor roots. Let $\theta$ be such a root and $I$ its group. For any $a\in\operatorname{im}B\cap k^I$ choose $y_0$ with $By_0=a$. Then $L(\theta)y_0=0$. Choose a $4\times4$ pivot minor of $L(t)$ invertible at $\theta$, using the constant rank-four slice. There is a polynomial vector $y(t)$ in $\ker L(t)$ with $y(\theta)=y_0$. For an explicit construction, take the free coordinates of $y_0$ times the pivot determinant divided by its value at $\theta$, and solve the pivot rows using the adjugate and the same constant denominator. The pivot coordinates evaluate to those of $y_0$. The other equations follow over $k(t)$ because the generic rank is four and therefore hold as polynomial identities.

The vector $D(t)B y(t)$ vanishes at $\theta$. Divide it by $t-\theta$ to get a polynomial vector $u(t)$ in the right comparison kernel. Its residue on $I$ after dividing by the constants $\lambda_i$ is exactly $a$, since on $I$ the weights are $\lambda_i(t-\theta)$. Multiply $u(t)$ by a polynomial vanishing at the other factor roots and equal to one at $\theta$. This kills the other residues. Taking such lifts for fixed bases of the finitely many target spaces and homogenizing to a sufficiently large common degree proves surjectivity of the binary residue map there.

The ideal of the primitive binary row has zero quotient in high degrees. Dehomogenizing in each of the two charts gives univariate polynomials of gcd one. Homogenizing a Bézout identity in each chart puts some power of $S$ and some power of $T$ into the ideal. Every monomial of sufficiently large total degree is then in it. Thus the binary dimension inequality becomes the equality $d'_g+a'_G=5+\epsilon$. This argument applies to the other side as well.

To recover exact planar orders directly from this equality, the test line can be chosen to avoid every other common zero of $g$ and $f$ as well as their exceptional directions at $x$. Primitivity implies that each ternary coordinate vector has finitely many common projective zeros. For an elementary proof, take a nonzero coordinate and a linear combination of coordinates avoiding its finitely many irreducible factors. The resulting two forms are coprime. In an affine chart their common zero set is finite by viewing them over $k(u)[v]$ and clearing the denominator in a univariate Bézout identity to get a nonzero polynomial in $u$ in the generated ideal. Doing the same in the other coordinate yields finitely many possible pairs. Homogenizing shows the argument applies on each of three projective charts. Over the algebraically closed application field, all factors of the binary gcd are linear. The chosen line makes its degree equal to the order at $x$. The binary equality then gives $s_g(x)=a'_G-a_G$ and likewise for $f$, independently of any Smith-order calculation.

This lifting also determines the divisorial pole test if needed. At an isolated restricted factor root, let $r_F$ be the rank of the projection of $\ker C$ to $I$. The lifting shows that this projected space contains $\Delta A_{G,I}$, where $\Delta$ is the diagonal of the nonzero slopes on $I$. The leading residue matrix is $G_I^{\mathsf T}\Delta^{-1}F_I$. Its rank is $r_F-a_{G,I}$ since the kernel on the projected output space is exactly $\Delta A_{G,I}$. This residue has rank at most one by specialization of the vanishing two-by-two minors of $(t-\theta)K$. Thus the rank-sum defect is zero or one and is precisely the test for regularity or a simple pole. It suffices to apply this on a line at a generic point of each factor line. One can factor the cleared rank-one matrix initially as $h f g^{\mathsf T}$ with $f,g$ primitive. A generic binary line avoiding all crossings and primitive base points has $d'_g=d_g$ and $a'_G=a_G$, and similarly for $f$. The two exact binary degrees force $d_f+d_g=p-1$, hence $h$ is constant. The earlier three-variable inequality can instead be used directly when the written pole and degree-sum facts are already available.

## Potential Lean interfaces

- Represent the polynomial-degree spaces by `MvPolynomial.homogeneousSubmodule` or by coefficients on the finite set of monomials of fixed degree. The local Mathlib source has `homogeneousSubmodule_eq_finsupp_supported`, multiplication by degrees, and the span of the variables in degree one. Its weighted-homogeneous development already obtains finite generation from the restricted-support monomial basis. Counting monomials of degree $n$ in two and three variables and reducing a linear form to a variable are the remaining low-degree-space interfaces.
- Keep the comparison and residue maps as maps of vector spaces over $k$ at one degree at a time. The quotient quantity in (3) is dimension of the cokernel of that degree map. This formulation uses rank-nullity and needs no Hilbert polynomial, sheaf, or Chern infrastructure.
- Model the jet target at $x$ as a coordinate vector indexed by exponent pairs $(i,j)$ with $i+j<s_x$. Taking coefficients after translation gives the jet map and makes its dimension immediate from the same monomial count. The interpolation proof provides explicit lifts of basis vectors and avoids a general Chinese remainder theorem.
- The existing `PoleIncidenceCharges` supplies the finite combinatorial lower bound from two orders at each point. Its input can be the orders and jet estimates above. It does not need a scheme-valued base length. [Existing charge interface](../lean/OctonionRank/LowerBound/PoleIncidenceCharges.lean)

This note is a mathematical source derivation. No Lean or numerical execution was used.
