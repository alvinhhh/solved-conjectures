"""Exact lower bounds for real-load efficiency comparisons. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

N = 160
C = Q(2, 5)
UNIT = 1 << 60
HALF = Q(1, 2)


def unit_log(t):
    """Enclose UNIT log(t) for 1 <= t <= 2 using integers."""
    if not 1 <= t <= 2:
        raise ArithmeticError(t)
    a, b = t.numerator - t.denominator, t.numerator + t.denominator
    p, q = a, b
    lower = 0
    for j in range(20):
        lower += 2 * UNIT * p // ((2*j + 1) * q)
        p *= a*a
        q *= b*b
    # Remainder <= (9/4) * (1/3)^41 / 41 < 1/UNIT.
    # Each of the 20 integer quotients contributes less than one unit.
    return lower, lower + 21


LOG_TWO = unit_log(Q(2))


@lru_cache(maxsize=8192)
def log_bounds(t):
    if t <= 0:
        raise ArithmeticError(t)
    e = t.numerator.bit_length() - t.denominator.bit_length()
    u = t / (Q(2)**e)
    if u < 1:
        u *= 2
        e -= 1
    lo, hi = unit_log(u)
    a, b = sorted(e*z for z in LOG_TWO)
    return Q(lo + a, UNIT), Q(hi + b, UNIT)


def lo(t):
    return log_bounds(t)[0]


def hi(t):
    return log_bounds(t)[1]


L = hi(Q(2))
B = lo(Q(2)) - hi(Q(2*N))/(2*N)


def improvement(a, x):
    if a <= Q(1, N):
        return Q(0)
    return (a-Q(1, N))*a*C*(1-x)/(2*(x + a*C*(1-x)))


def verify(A, Bnd, X, Y):
    """Lower bounds valid on [A,Bnd] x [X,Y]."""
    lam = -hi(1-A)
    w = -lo(1-Y)
    fixed = B*lam/(lam+w)
    if fixed + Bnd*lo(X) + improvement(A,Y) > 0:
        return 'E2'
    zlo, zhi = X/(1+X), Y/(1+Y)
    edge = zhi + C*Y*(1-X)/(1+X)**3
    if edge < A:
        v = C*X*(1-Y)/(1+Y)**2
        gain = Q(2*N,N+1)*(HALF-Bnd)**2 + lo(1+X)
        gain += Q(N-1,2*N)*v/(1+2*v) + lo(1-edge/A)/N
        if gain > L*w/(lam+w):
            return 'E1'
    if zhi <= A:
        error = min(Y, 1/(4*N*N*zlo*(1-zlo)))
        minus_h = Bnd*lo(Bnd) + (1-Bnd)*lo(1-Bnd)
        gain = fixed + minus_h + lo(1+X) - error
        if gain + improvement(zlo-Q(1,2*N),Y) > 0:
            return 'E3'
    return None


def main():
    if 9*UNIT >= 4*41*3**41:
        raise ArithmeticError("log remainder")
    if not (Q(693,1000) < lo(Q(2)) <= L < Q(694,1000) and B > Q(67,100)):
        raise ArithmeticError("constant bounds")
    # Bounds used for the small-size tail estimate.
    if not (hi(Q(5)) < Q(161,100) and hi(Q(5,4)) < Q(224,1000)
            and lo(Q(6))/4 > Q(44,100)):
        raise ArithmeticError("tail bounds")
    counts = Counter()
    depth = 0
    work = [(Q(1,32), HALF, Q(1,1024), Q(4,5), 0)]
    while work:
        a,b,x,y,d = work.pop()
        answer = verify(a,b,x,y)
        if answer is not None:
            counts[answer] += 1
            depth = max(depth,d)
            continue
        if d >= 56:
            raise ArithmeticError(('unresolved', a,b,x,y))
        if b-a > y-x:
            mid = (a+b)/2
            work.extend(((a,mid,x,y,d+1),(mid,b,x,y,d+1)))
        else:
            mid = (x+y)/2
            work.extend(((a,b,x,mid,d+1),(a,b,mid,y,d+1)))
    print(f"m >= {N}, complete. leaves {sum(counts.values())}, depth {depth}")
    print(*sorted(counts.items()))


if __name__ == "__main__":
    main()
