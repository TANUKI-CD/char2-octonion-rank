# Koszul inverse in spin coordinates

[Lean source](../OctonionRank/LowerBound/SpinKoszul.lean)

The coordinates of the domain and target come in three indexed spin pairs and carry the constant, linear, and quadratic first coordinates, in that order. Each spin entry is a four-vector in the copy space. The equivalence has block matrix with zero diagonal and the three spin slices in the complementary off-diagonal positions. Its displayed inverse follows by solving for the six vector coordinates in characteristic two.

A homogeneous conic pair $(s,t)$ gives the vector $(s^2,st,t^2)$. Inserting a fixed copy pair along these three coordinates encodes the tensor product of that vector with the copy pair. A second homogeneous conic pair and two copy covectors apply the corresponding tensor-product pairing. The inverse pairing factors as the determinant of the two conic pairs times one bilinear expression in the spin columns and rows. The characteristic-two determinant uses addition. This identity also applies when the homogeneous coordinates represent infinity.
