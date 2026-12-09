"""Verify the 16-term Laurent degeneration in the Zorn basis over F_2."""

from itertools import product
from check_binary_witness import zorn

DIM = 8
A = (0, 14, 13, 11, 1, 2, 4, 15)
B = (0, 9, 10, 12, 14, 13, 11, 7)
C = (0, 9, 10, 12, 1, 2, 4, 8)
CUBE = 0b1111


def one_plus_t_power(exponent):
    """Encode an F_2[t] polynomial by its bit vector, least degree first."""
    polynomial = 1
    for _ in range(exponent):
        polynomial ^= polynomial << 1
    return polynomial


def numerator(a, b, c):
    polynomial = 0
    for s in range(CUBE + 1):
        # This is t^4 times the contribution of the summand indexed by s.
        exponent = ((a & s).bit_count() + (b & s).bit_count()
                    + ((CUBE ^ c) & (CUBE ^ s)).bit_count())
        polynomial ^= one_plus_t_power(exponent)
    return polynomial


def main():
    basis = [[int(i == j) for j in range(DIM)] for i in range(DIM)]
    for i, j, k in product(range(DIM), repeat=3):
        expected = zorn(basis[i], basis[j])[k] % 2
        assert int(A[i] ^ B[j] == C[k]) == expected, (i, j, k)
        polynomial = numerator(A[i], B[j], C[k])
        assert (polynomial & 0b1111) == 0, (i, j, k)
        assert ((polynomial >> 4) & 1) == expected, (i, j, k)
    print("PASS: all 512 coefficients of the 16-term Laurent sum are regular")
    print("PASS: their specializations agree with split octonion multiplication")


if __name__ == "__main__":
    main()
