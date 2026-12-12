"""Check the printed and replacement examples and run two endpoint certificates."""
from fractions import Fraction
from math import comb
from pathlib import Path
import subprocess
import sys


def compare_examples():
    # For rates in tenths, encode the coefficients of each density by signs.
    # If z = exp(t/10), the determinant term has exponent -(i+j).
    coeff = {}
    for a in (10, 20, -30):
        for b in (11, 32, -43):
            degree = 73 - abs(a) - abs(b)
            coeff[degree] = coeff.get(degree, 0) + a*b*(abs(b)-abs(a))
    if min(coeff) != 0 or max(coeff) != 52:
        raise ArithmeticError("unexpected determinant degree")
    # z^62 times the cleared determinant, in powers of z-1.
    p = [sum(v * comb(d+62, i) for d, v in coeff.items()) for i in range(115)]
    if p[:2] != [0, 0] or min(p[2:]) <= 0:
        raise ArithmeticError("coefficient check failed")
    print("Printed pair: coefficients 0 and 1 vanish, all 113 others are positive.")

    # For the replacement, exp(-t) = 5/6.
    def density(a, b):
        q = Fraction(5, 6)
        f = a*q**a + b*q**b - (a+b)*q**(a+b)
        df = (a+b)**2*q**(a+b) - a*a*q**a - b*b*q**b
        if f <= 0:
            raise ArithmeticError("nonpositive density")
        return f, df

    f, df = density(27, 38)
    g, dg = density(28, 50)
    determinant = df*g-f*dg
    if not -2076296 < 10**10 * determinant < -2076295:
        raise ArithmeticError("slope 12 witness failed")
    print("Replacement: -2076296 < 10^10 D < -2076295.")


if __name__ == "__main__":
    compare_examples()
    here = Path(__file__).resolve().parent
    for script in ("enclose_direction.py", "independent.py"):
        # The independent interval calculation requires enabled assertions.
        subprocess.run([sys.executable, "-EB", script], cwd=here, check=True)
