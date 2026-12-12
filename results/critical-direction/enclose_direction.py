"""Refine the critical-direction interval by two further point evaluations."""
from critical import C0, C1, I, S, X0, X1, B0, B1, bounds, check, main


def refine():
    # The two coordinates are rational test inputs, not an assumed root.
    p = 6329766277200386302418286227294
    q = 2765400450674146138703641622835
    a = 10663648278537377689 * 10**12
    b = a + 10**12
    check(S == 10**30 and X0 < p < X1 and B0 < q < B1, "test input")
    check(C0 < a < b < C1, "slope range")
    _, L, dx, db, *_ = bounds(p, p, q, q, I(a))
    tangent = L + dx*I(X0-p, X1-p) + db*I(B0-q, B1-q)
    val = bounds(p, p, q, q, I(b))[1]
    check(tangent.l > 0 and val.h < 0, "inconclusive refinement")
    print(a, "< 10^30 times the critical direction <", b)
    print("Scaled margins", tangent.l, -val.h)


if __name__ == "__main__":
    main()
    refine()
