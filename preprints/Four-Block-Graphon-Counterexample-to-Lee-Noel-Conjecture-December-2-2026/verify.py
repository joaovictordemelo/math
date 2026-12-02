#!/usr/bin/env python3
"""Exact finite certificate for the Lee--Noel paw-pair counterexample."""
from fractions import Fraction
from itertools import product

M = ((61, 1, 32, 32), (1, 61, 32, 32),
     (32, 32, 3, 63), (32, 32, 63, 3))
DEN = 4**4 * 64**4


def numerator(A):
    return sum(A[i][j] * A[j][k] * A[k][i] * A[i][l]
               for i, j, k, l in product(range(4), repeat=4))


def main():
    C = tuple(tuple(64-v for v in row) for row in M)
    sigma = (2, 3, 0, 1)
    assert all(0 <= M[i][j] <= 64 and M[i][j] == M[j][i]
               for i, j in product(range(4), repeat=2))
    assert all(M[sigma[i]][sigma[j]] == C[i][j]
               for i, j in product(range(4), repeat=2))
    red, blue = Fraction(numerator(M), DEN), Fraction(numerator(C), DEN)
    assert red == blue == Fraction(8371849, 134217728)
    assert red < Fraction(1, 16)
    pair = red**2 + blue**2
    assert pair == Fraction(70087855678801, 9007199254740992)
    assert pair < Fraction(1, 128)
    print('Paw numerator:', numerator(M))
    print('Red and blue densities:', red, blue)
    print('Paw-pair density:', pair)
    print('Deficit:', Fraction(1, 128) - pair)
    print('All exact checks passed.')


if __name__ == '__main__':
    main()
