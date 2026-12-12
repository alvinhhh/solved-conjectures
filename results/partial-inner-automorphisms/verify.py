"""Check bounded instances of the integer matrix calculations in PROOF.md."""
from itertools import product

I, ZERO = (1, 0, 0, 1), (0, 0, 0, 0)
T, U = (1, 0, 1, 1), (1, 0, -1, 1)
P, Q = (1, 1, 0, 1), (0, 1, 0, 0)


def mul(x, y):
    return tuple(sum(x[2*i+k] * y[2*k+j] for k in range(2))
                 for i, j in product(range(2), repeat=2))


def phi(g, h, a):
    if a is None:
        return None
    gh = mul(g, h)
    if mul(gh, a) == a == mul(a, gh):
        return mul(mul(h, a), g)
    return None


def check(ok, case):
    if not ok:
        raise ArithmeticError(case)


def main():
    check(mul(U, T) == I == mul(T, U) and mul(Q, Q) == ZERO, "generators")
    check(phi(P, I, Q) == Q and phi(P, I, phi(T, U, Q)) is None, "separation")
    for a in product(range(-5, 6), repeat=4):
        image = phi(P, I, a)
        check(image == (a if a[0] == a[2] == a[3] == 0 else None), ("domain", a))
        check(phi(U, T, phi(T, U, a)) == a, ("inverse", a))
    for b in range(-40, 41):
        v = phi(P, I, (0, b, 0, 0))
        for n in range(1, 101):
            v = phi(T, U, v)
            check(v == (n*b, b, -n*n*b, -n*b), ("conjugation", b, n))
            check(phi(P, I, v) == (ZERO if b == 0 else None), ("return", b, n))
    print("Verified 14,641 matrices and 8,100 iterated conjugations.")


if __name__ == "__main__":
    main()
