"""Verify all 1,023 quarter-crossing tests from the tangent numbers.

No Bernoulli rows are generated. The tangent-number recurrence comes from
d/dx = (1 + t*t) d/dt for t = tan x. See README.md.
"""
from math import gcd, lcm


def bernoulli_even(size):
    # Start on the diagonal with the leading coefficients of the
    # derivative polynomials. Each update takes one more derivative.
    tangent = [0, 1]
    for j in range(2, size + 1):
        tangent.append((j - 1) * tangent[-1])
    for k in range(2, size + 1):
        for j in range(k, size + 1):
            tangent[j] = (j-k) * tangent[j-1] + (j-k+2) * tangent[j]
    fractions = [(1, 1)]
    for j in range(1, size + 1):
        power = 4**j
        num = (-1)**(j-1) * (2*j) * tangent[j]
        den = power * (power - 1)
        common = gcd(num, den)
        fractions.append((num // common, den // common))
    multiple = lcm(*(den for _, den in fractions))
    return [num * (multiple // den) for num, den in fractions], multiple


def main():
    b, den = bernoulli_even(1023)
    if 6*b[1] != den or 30*b[2] != -den or 42*b[3] != den:
        raise ArithmeticError("Bernoulli normalization")
    for r in range(2, 2048, 2):
        t = r // 4
        for k in (t, t+1):
            # Independent monomial conversion. The indices r-j stay ≥ 2
            # except at r=2, k=1 where the B_1 term must be included.
            result = -den // 2 if r == 2 and k == 1 else 0
            choose = 1
            for j in range(0, k+1, 2):
                result += choose * b[(r-j)//2]
                choose = choose * (k-j) * (k-j-1) // ((j+1)*(j+2))
            sign = 1 if r % 4 == 2 else -1
            if (1 if k == t else -1)*sign*result <= 0:
                raise ArithmeticError((r, k))
    print("PASS  1023 even crossings from independent tangent numbers")


if __name__ == "__main__":
    main()
