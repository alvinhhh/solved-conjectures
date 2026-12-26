#!/usr/bin/env python3
"""Exact finite checks for the uniform upper bound, Section 6.

Run with Python 3.10 or later. Only the standard library is required.
The rounding theorem, the four-subset theorem for (6,4), and the analytic
reductions to (1), (2), (5) and (8) are inputs, not established here.
All decision tests use integers or fractions. Failure raises an exception
even under python -O.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Rat
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, isqrt, lcm


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


ROOT_SCALE = 10**12
LEVEL_SCALE = 10**10


def sqrt_floor(x):
    require(x >= 0, "negative radicand")
    return Rat(isqrt((x.numerator * ROOT_SCALE**2) // x.denominator), ROOT_SCALE)


def sqrt_upper(x):
    return sqrt_floor(x) + Rat(1, ROOT_SCALE)


def upper(x):
    """Round a nonnegative level up to limit denominator growth."""
    return Rat(-((-x * LEVEL_SCALE) // 1), LEVEL_SCALE)


def radius(p, q):
    return Rat(q * (p - q), p - 1)


def target(p, q, k):
    a, j = divmod(k - q, p)
    c = k - 2 * a - 1
    require(a >= 0 and c > 2, ("beta domain", p, q, k))
    return 1 + (radius(p, q) - 1) / (1 + radius(p, j) / (c * (c - 2)))


def six_sign_check():
    # Every possible scaled vertex in the five-coordinate pair-sum lemma.
    for z in product((-1, 0, 1), repeat=5):
        values = [abs(z[i] + z[j]) for i in range(5) for j in range(i)]
        require(sum(values)**2 >= 4 * sum(x*x for x in values), z)


def positive_quartic(coeff, end):
    """Sufficient certificate of strict positivity on [0,end].

    Convert from powers of t to the degree-four Bernstein basis in t/end.
    Positive control values suffice. If necessary subdivide at 1/2 by
    de Casteljau's algorithm. An inconclusive test never accepts a level.
    """
    power = [c * end**i for i, c in enumerate(coeff)]
    control = [sum(power[i] * Rat(comb(j, i), comb(4, i))
                   for i in range(j + 1)) for j in range(5)]

    def check(row, depth):
        if min(row) > 0:
            return True
        if depth == 0 or row[0] <= 0 or row[-1] <= 0:
            return False
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(a+b)/2 for a, b in zip(row, row[1:])]
            left.append(row[0])
            right.append(row[-1])
        return check(left, depth-1) and check(right[::-1], depth-1)

    return check(control, 10)


@dataclass(frozen=True)
class Bounds:
    h: Rat
    X: Rat
    diagonal: Rat
    pair: Rat
    aa: Rat
    ss: Rat
    variance_radius: Rat


@cache
def geometry(p, tau, R, C, lam, gap):
    """Here tau is unsigned. The group calculation restores the sign."""
    n = p - tau
    require(n >= 6 and n % 2 == 0 and (p != 7 or n == 6), "balanced slice")
    y = Rat(tau, p-2)
    P, Q = Rat(p, p-1), Rat(p, p-2)
    scale = 1 + Rat(tau, p)
    # Fourth moment after retaining the negative term, divided by n/(n-1).
    H2 = scale**2 * (3 if p == 7 else Rat(3*n-8, n-3))
    L2 = H2 / C**2
    alpha = lam * (C + 2*y*scale)
    slope = lam*H2 - alpha
    curvature = 2*Q - P
    b = p*Q/R
    require(curvature > 0 and slope >= 0 and b >= alpha > 0, "geometry signs")

    # At a component maximum, u = 1/[2(1+sqrt(1-1/W))].
    # The cap decreases with cost. Use its upper bound also for delta.
    # From pu*m = sum_i (u-w_i)v_i retain the full divisor pu.
    W = R - gap
    require(W > 1 and gap > 0, "cost domain")
    cap = 1 / (2 * (1 + sqrt_floor(1-1/W)))
    mean = 1 - W/(p*cap)
    require(mean >= 0, "mean cap")
    rho = sqrt_upper(L2 * (gap + cap - R/p))
    require(rho < 1, "local quadratic")
    center = y*mean / (2*(1-rho))
    h = upper(center + sqrt_upper(center**2 + gap*rho/(1-rho)))
    for _ in range(32):
        X = gap + h*h
        base = P - 2*Q*mean
        if base <= alpha*X:
            break
        improved = upper(y*mean + sqrt_upper(L2 * X**2 / (base+slope*X)))
        if improved >= h:
            break
        h = improved

    # For ||h|| <= limit, square (5) with t=||m|| and A <= X-Rt^2.
    # A successful test proves ||h|| < proposed for all such unit columns.
    # The polynomial is (proposed-yt)^2 [P-2Qt+curvature*t^2
    #                                  +slope*(X-Rt^2)] - L2*(X-Rt^2)^2.
    def excludes(limit, proposed):
        X = gap + limit**2
        end = sqrt_upper(X/R)
        require(P-alpha*X > Q**2/(curvature+alpha*R), "unit diagonal")
        if proposed <= y*end:
            return False
        factors = (P+slope*X, -2*Q, curvature-slope*R)
        coeff = [-L2*X**2, 0, 2*L2*R*X, 0, -L2*R**2]
        for i, x in enumerate((proposed**2, -2*proposed*y, y*y)):
            for j, z in enumerate(factors):
                coeff[i+j] += x*z
        return positive_quartic(coeff, end)

    # Enlarge until a level separates the component maximum. In the
    # smaller dimensions, also prove successively smaller uniform bounds.
    for _ in range(160):
        if excludes(h, h):
            break
        h += Rat(1, 512)
    else:
        raise ArithmeticError("no separating level")
    if p < 13:
        for i in range(6, 14):
            step = Rat(1, 2**i)
            while excludes(h, h-step):
                h -= step
    X = gap + h*h
    end = sqrt_upper(X/R)

    # Complete the square jointly for one or two distinct columns.
    def intercept(count):
        return count*P - (count*Q)**2 / (p*Q + count*curvature)

    baseline = intercept(1) - b*X
    require(baseline > 0, "original diagonal")

    def minimum(count):
        if y:
            return intercept(count) - max(b, count*alpha)*X
        saving = 1 - 1/(lam*C**2)
        require(saving > 0, "central saving")
        return intercept(count) - b*gap - max(0, count*alpha-b*saving)*X

    dm, pair = minimum(1), minimum(2)
    require(dm > 0, "diagonal")
    aa = L2*X / (intercept(1) + slope*X)
    ss = y**2 * X*p / (4*R*dm)
    return Bounds(h, X, dm, pair, aa, ss, h + y*end)


def maximum(a, b, c, low, high):
    """Maximize 0 and a*n^2+b*n+c over every integer in [low,high]."""
    if high < low:
        return Rat(0)
    den = lcm(a.denominator, b.denominator, c.denominator)
    A, B, C = (v.numerator * (den // v.denominator) for v in (a, b, c))
    value = (A*low+B)*low+C
    delta = A*(2*low+1)+B
    best = 0
    for _ in range(low, high+1):
        if value > best:
            best = value
        value += delta
        delta += 2*A
    return Rat(best, den)


def comparison(p, q, k, B, gap):
    R = radius(p, q)
    gamma = Rat(p-2*q, p-2)
    C = 4*R/p
    lam = Rat(comb(p, 2)*comb(p-2, 2), 8*comb(q, 2)*comb(p-q, 2))
    require(gap >= R-B > 0, "gap")
    G = geometry(p, abs(p-2*q), R, C, lam, gap)
    full = k-q
    if full >= 2:
        require(G.pair*(p-q)**2 > (2*p*G.h)**2, "exchange")

    a, j = divmod(full, p)
    eta = 1 - Rat(2*j, p)
    H = eta * Rat(p, p-2)
    J = Rat(j*(p-j), p)
    K, ell = k-gamma, p-q+gamma
    require(K > 0 and ell > 0, "group denominators")
    # Use the factored expression, then check it against the original T.
    c = k-2*a-1
    F = (R-1)/(c*(c-2) + radius(p, j))
    require(F > 0 and F*(K*K - 2*H*K + radius(p, j)) == R-gamma**2, "F")
    beta = target(p, q, k)
    require(R-F*radius(p, j) == beta <= B, "beta comparison")
    u = (gamma + F*H)/K
    linear = (F-u)/C + F*eta*gamma*lam
    ma = 1 - F*lam*C*J - linear**2/(F*lam)
    require(ma > 0, "completed square")

    scale = (p/ell)**2
    V = scale*G.variance_radius**2
    S = p*G.X/R
    require(V > 0 and S > 0, "penalty denominators")
    variance = -2*(F*(K-H) + u*ell)/p
    deficit = F*H + (F-u)*gamma
    # R_i = n^2 - (2a+3)n + (a+1)(a+2). Size one has V_i=0.
    # Each admissible split pays for both coefficient reductions because
    # V_i <= V and E[s_i] <= S. It suffices to find one successful split.
    for share in (Rat(1), Rat(3, 4), Rat(1, 2), Rat(1, 4), Rat(0),
                  Rat(4, 5), Rat(3, 5), Rat(2, 5)):
        v = share*F*G.diagonal/V
        s = (1-share)*F*G.diagonal/S
        mv = maximum(F-v, variance+(2*a+3)*v, -(a+1)*(a+2)*v, 2, full+1)
        ms = beta/p - maximum(-s, deficit+(2*a+3)*s,
                              -deficit*(1+Rat(full, p))-(a+1)*(a+2)*s,
                              1, full+1)
        mz = max(0, 1-F+2*u+scale*mv)
        if ms <= 0:
            continue
        if mz*(G.aa*ms + G.ss*ma) < ma*ms:
            return "Cauchy"
        # At p=7 the two nontrivial corners of the directional test
        # use A=X, t^2=H2*X^2 and the limit A=0, respectively.
        if p == 7 and mz*G.aa < ma and mz*G.ss < ms:
            return "directional"
    raise ArithmeticError("quadratic comparison")


def run():
    six_sign_check()
    counts = Counter()
    digest = sha256()
    directional = []
    for p in range(6, 100):
        mid = (p+1)//2
        L = radius(p, mid)
        require(max(radius(p-1, i) for i in range(p)) <= L-Rat(1, 5),
                ("fewer fractional entries", p))
        candidates = []
        for k in range(max(4, mid), 5*p):
            counts["cardinalities"] += 1
            B = max(target(p, i, k) for i in range(p//2, mid+1))
            if k == mid:
                require(B == L, ("central target", p, k))
                counts["central"] += 1
                continue
            if (p, k) == (6, 4):
                require(B == Rat(8, 5), "four-subset target")
                counts["four-subset"] += 1
                continue
            require(L-Rat(1, 5) <= B <= L, ("rounding bound", p, k))
            candidates.append((k, B))
        worst = min(B for _, B in candidates)
        radii = [radius(p, i) for i in range(p)]
        for k, B in candidates:
            counts["finite"] += 1
            for q in range(1, min(k, p-1)+1):
                counts["masses"] += 1
                if radii[q] <= B:
                    counts["rounded"] += 1
                    continue
                try:
                    require(min(q, p-q) >= 3, "small slice")
                    gap = radii[q] - (worst if p >= 13 else B)
                    method = comparison(p, q, k, B, gap)
                except ArithmeticError as exc:
                    raise ArithmeticError((p, k, q, str(exc))) from exc
                if method == "directional":
                    directional.append((p, k, q))
                if k-q < 2:
                    counts["at most one full entry"] += 1
                if abs(p-2*q) > 1:
                    counts["noncentral"] += 1
                counts[method] += 1
                counts["survivors"] += 1
                counts["group sizes"] += k-q+1
                digest.update(f"{p},{k},{q}\n".encode("ascii"))
    require(counts["masses"] == counts["rounded"] + counts["survivors"],
            "incomplete mass partition")
    # Independent domain counts catch accidental changes to loop bounds.
    require((counts["cardinalities"], counts["finite"], counts["masses"],
             counts["survivors"], counts["group sizes"]) ==
            (22183, 22089, 1412205, 43512, 5372295), "coverage")
    print(dict(counts))
    print("directional (p,k,q)", directional)
    print("surviving (p,k,q) SHA-256", digest.hexdigest())


if __name__ == "__main__":
    run()
