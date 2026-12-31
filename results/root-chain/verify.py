"""Rational interval examples for the square-root chain."""
from math import isqrt

S = 10**220


def checked(n, q):
    def root(j):
        r = isqrt(S*S*(n+j*q)//q)
        return r, r+1

    (a, A), (b, B), (c, C), (d, D) = map(root, (-1, 0, 1, 2))
    # Upper and lower bounds for 3qS times the two power expressions.
    high_l = 2*((n+2*q)*D - n*b - (n+q)*c + (n-q)*A)
    low_u = 4*((n+q)*c - 2*n*B + (n-q)*a)
    high_u = 4*((n+q)*C - 2*n*b + (n-q)*A)
    if not (high_l*B < 3*q*S*S < low_u*b and high_u < 3*q*(c-A)):
        raise ArithmeticError((n, q))


if __name__ == "__main__":
    cases = [(q+i, q) for q in (1, 7, 101) for i in range(1024)]
    cases += [(10**k, 1) for k in range(4, 51)]
    cases += [(10**k+1, 10**k) for k in range(4, 51)]
    for num, den in cases:
        checked(num, den)
    print(f"Verified {len(cases)} inputs by integer square-root enclosures.")
