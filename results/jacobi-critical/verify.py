"""Rational verification of the Legendre degree-seven counterexample."""
from fractions import Fraction as F
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


def legendre(n):
    p0, p1 = [F(1)], [F(0), F(1)]
    for j in range(1, n):
        b = F(j*j, 4*j*j-1)
        previous, p0, p1 = p0, p1, [F(0)]+p1
        for i, v in enumerate(previous):
            p1[i] -= b*v
    return p1


def verify(p):
    n = len(p)-1
    for j in range(n):
        require(sum(2*v/(1+i+j) for i,v in enumerate(p) if (i+j)%2 == 0) == 0,
                "orthogonality")
    for i, c in enumerate(p):
        top = p[i+2]*(i+2)*(i+1) if i+2 <= n else 0
        require(top-i*(i+1)*c == -n*(n+1)*c, "differential equation")
    require(not any(p[::2]) and p[-1] == 1, "odd monic")
    require(sum(map(abs, p)) < 4, "coefficient sum")
    return sum(p[i]/i for i in range(1, n+1))


def main():
    require(sys.argv[1:] in ([], ["--bad"]), "usage: verify.py [--bad]")
    a = F(1, 10000)
    p5, p7 = legendre(5), legendre(7)
    if sys.argv[1:]:
        p7[1] = -F(34, 429)
    i5, i7 = verify(p5), verify(p7)
    require((i5, i7) == (F(64,945), -F(256,15015)), "integrals")
    require(0 < a < 1 and i5 > 8*a and -i7 > 8*a, "signs")
    low = (-i7-8*a)/(i5+8*a)
    slope = F(56,30)*p5[1]
    require(slope == F(4,9) and p7[1] == -F(35,429), "derivative")
    require(low > -p7[1]/slope == F(105,572), "threshold")
    print("n=7 m=2 alpha=beta=0 a=", a)
    print("I5(0), I7(0) =", i5, i7)
    print("C >", low, "> 105/572")
    print("Q7'(0) >", p7[1]+low*slope)


if __name__ == "__main__":
    main()
