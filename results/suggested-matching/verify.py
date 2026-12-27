"""Exact inequalities for fixed maximum 2- and 3-matching suggestions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Bounds from consecutive partial sums of the alternating series for exp(-1).
Q_LO = sum(F((-1) ** i, factorial(i)) for i in range(20))
Q_HI = Q_LO + F(1, factorial(20))
P = F(63212055, 10**8)
C = F(318, 1000)
DELTA = F(379, 100000)


def two():
    """Lower and upper endpoints for each scalar used in the path proof."""
    require(F("0.36787944") < Q_LO < Q_HI < F("0.36787945"), "exponential bracket")
    lo, hi = 1 - Q_HI, 1 - Q_LO
    g, g_hi = (1 - Q_HI**3) / 3, (1 - Q_LO**3) / 3
    h = (1 - Q_HI**2) / 2
    bonus = lo**3 / 6 - hi**4 / 6 + lo**5 / 30
    end = lo**3 / 6 - hi**4 / 24
    far = lo**3 / 6 - hi**4 / 8
    loss = 2 * g_hi - lo
    require(F(".63347528775475") < 2*g < 2*g_hi < F(".63347528775476"), "ratio")
    require(0 < 2*g - hi <= loss < F(".001355"), "short-path loss")
    require(2*h - 3*g_hi + 2*(end + far) > F(".0296") > g_hi/16, "five vertices")
    require(2*bonus > F(".0376") > g_hi/16, "long increments")
    require(h > g_hi*F(9, 8), "parallel pair")
    require(g/32 > loss and g/216 > F(".00146") > loss, "small horizons")
    require(g*F(2, 3)**6/16 > F(".00173") > loss, "large horizons")
    require(3*g_hi/(1+lo) < F(".583"), "pendant example")
    require(0 < lo-F(1, 2) < hi-F(1, 2) < lo*(1-Q_HI**2), "coin bias")
    print("Degree two: path, cycle, deficiency, tie and coin inequalities passed")


# Each key is a vertex class. In class D exactly one edge must lead to class C.
DEG = dict(A=2, B=3, C=3, D=2, E=1, F=1, G=2)
ALLOWED = dict(A="ABDE", B="ABDE", C="DFG", D="ABCDE", E="ABDE", F="C", G="C")
# Credit per label to the alphabetically earlier class in ten-thousandths.
SHARE = dict(AB1=1498, AB2=1591, AD1=1427, AE1=1591, BD1=889, BE1=1074,
             CD1=1994, CF1=2693, CG1=1983, CG2=3046, DE1=1069)
EXPECTED = (110, 1, 5, 16, 37, 65, 90, 104, 109, 110, 110, 110)
DISTINCT = (93, 1, 5, 16, 35, 58, 80, 89, 92, 93, 93, 93)


def canonical(v, w, a, h):
    return v, min(tuple((w[i], a[i], tuple(h[i][j] for j in order)) for i in order)
                  for order in permutations(range(len(w))))


def compatible(v, neighbors):
    """Necessary conditions on a partially specified list of incident labels."""
    if len(neighbors) > DEG[v] or any(x not in ALLOWED[v] for x in neighbors):
        return False
    return v != "D" or (neighbors.count("C") <= 1 and len(neighbors) - neighbors.count("C") <= 1)


def stars():
    for v in DEG:
        for n in range(1, DEG[v]+1):
            for w in combinations_with_replacement(ALLOWED[v], n):
                for a in product(range(1, DEG[v]+1), repeat=n):
                    if sum(a) != DEG[v] or not compatible(v, "".join(y*r for y, r in zip(w, a))):
                        continue
                    if any(not compatible(y, v*r) for y, r in zip(w, a)):
                        continue
                    pairs = list(combinations(range(n), 2))
                    room = [DEG[y] - a[i] for i, y in enumerate(w)]
                    for links in product(*(range(1+min(room[i], room[j])) for i, j in pairs)):
                        h = [[0]*n for _ in range(n)]
                        for (i, j), t in zip(pairs, links):
                            h[i][j] = h[j][i] = t
                        if any(not compatible(y, v*a[i]+"".join(z*t for z, t in zip(w, h[i])))
                               for i, y in enumerate(w)):
                            continue
                        # Exceptional components are handled as wholes. The redundant
                        # B roots of the second exceptional component also pass below.
                        if v == "A" and ((w == ("A", "A") and links == (1,)) or
                                         (w == ("B", "B") and links == (2,))):
                            continue
                        yield v, w, a, h


@lru_cache(None)
def first(m, k):
    """Horizon zero denotes the Poisson lower bound throughout this file."""
    require(k >= 1 and (m == 0 or k <= m), "impossible neighborhood")
    return (1 - (1 - P)**k)/k if m == 0 else (1 - F(m-k, m)**m)/k


@lru_cache(None)
def extra(m, k, ell):
    require(k >= 2 and ell >= 2, "impossible blocking event")
    if m == 0:
        # Expand (1-x)^(k-2) and (1-z)^(ell-2) in the triple integral.
        return sum((-1)**(i+j) * comb(k-2, i) * comb(ell-2, j) * P**(i+j+3)
                   / ((j+1)*(j+2)*(i+j+3)) for i in range(k-1) for j in range(ell-1))
    union = min(m, k+ell-1)
    require(union >= k+1, "blocker outside neighborhood")
    a, b, d, r = F(1), F(0), F(0), F(0)
    for _ in range(m):
        a, b, d, r = a*(m-union)/m, (b*(m-k)+a)/m, (d*(m-k+1)+b)/m, r+d/m
    return r


def margin(m, v, w, a, h):
    """Subtract the required credit and add every directed contribution at v."""
    p = first(m or 12, 1)
    total = -C * dict(A=1, B=1, C=2, D=p, E=p, F=0, G=0)[v] - DELTA*(v in "BC")
    for i, y in enumerate(w):
        k = DEG[v] + DEG[y] - a[i]
        base = first(m, k)
        if y == v:
            total += a[i]*base/2
        else:
            share = F(SHARE["".join(sorted(v+y)) + str(a[i])], 10000)
            total += a[i]*(share if v < y else base-share)
        for j, z in enumerate(w):
            if i == j:
                continue
            outside = DEG[z] - a[j] - sum(h[j])
            require(outside >= 0, "negative free degree")
            if outside:
                total += a[i]*a[j]*outside*extra(m, k, DEG[z]+3-a[j]-h[i][j])
            for r, u in enumerate(w):
                if r != i and h[j][r]:
                    ell = DEG[z]+DEG[u]-h[j][r]-a[j]-a[r]-h[i][j]-h[i][r]+1
                    total += a[i]*a[j]*h[j][r]*extra(m, k, ell)
    return total


def three():
    require(0 < P <= 1-Q_HI and 0 < DELTA < C, "constant bounds")
    require(1-(1-P)**3 >= 3*C-DELTA and 1-(1-P)**4 >= 3*C+2*DELTA, "triangles")
    ratio = (1-F(1, 2)**8) / (2-F(1, 2)**8-F(7, 8)**8)
    require(ratio == F(1114112, 1848273) < F(".603"), "arbitrary tie")
    for m, expected in enumerate(EXPECTED):
        margins, unique = [], {}
        for v, w, a, h in stars():
            labels = sum(DEG[y] for y in w) - sum(map(sum, h)) // 2
            if m and labels > m:
                continue
            slack = margin(m, v, w, a, h)
            require(isinstance(slack, F) and slack >= 0, (m, v, w, a, h, slack))
            key = canonical(v, w, a, h)
            require(unique.setdefault(key, slack) == slack, "neighbor ordering")
            margins.append(slack)
        require(len(margins) == expected, "incomplete star list")
        require(len(unique) == DISTINCT[m], "missing canonical configuration")
        least = min(margins)
        require(least >= F(1, 5000) if m else least > F(".000116"), "margin")
        print(m or "Poisson", len(margins), "rows,", len(unique), "distinct, minimum slack", least)


if __name__ == "__main__":
    two()
    three()
