"""Independent exact checks. The proofs do not depend on these finite tests."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, combinations


def counts(columns, p):
    """Numerators over p.denominator ** len(columns)."""
    a, b = p.numerator, p.denominator - p.numerator
    weights = [1] + [0] * ((1 << max(columns).bit_length()) - 1)
    for col in columns:
        weights = [b*w + a*weights[s ^ col] for s,w in enumerate(weights)]
    return weights


def check(k, n, a, b):
    """Every full rank sketch is equivalent to an identity plus sorted columns."""
    basis = tuple(1 << i for i in range(k))
    checked = 0
    scaled = (a/b)**k * F(a.denominator, b.denominator)**n
    e = b.denominator
    walsh = [(e-2*b.numerator)**w * e**(n-w) for w in range(n+1)]
    for extra in multisets(range(1 << k), n-k):
        cols = basis + extra
        d0, d1 = (counts(cols, p) for p in (a, b))
        assert sum(d0) == a.denominator**n and sum(d1) == e**n
        differences = [x*scaled.denominator - y*scaled.numerator for x,y in zip(d0,d1)]
        assert min(differences) >= 0
        assert (min(differences) == 0) == (not any(extra))
        transform = sum(walsh[sum((u & v).bit_count() % 2 for v in cols)]
                        for u in range(1 << k))
        assert transform == (d1[0] << k)
        checked += 1
    if n > k:
        cols = basis + ((1 << k)-1,) + (0,)*(n-k-1)
        for p in (a, b, F(0)):
            g = 1-p+p*(p/(1-p))**k
            assert F(counts(cols,p)[0], p.denominator**n) == (1-p)**k*g
    return checked


def pair_check():
    """Test the one-extra-column condition by solving the two-by-two channels."""
    tested = 0
    for a,b in combinations((F(i,32) for i in range(1,16)),2):
        ta,tb = a/(1-a),b/(1-b)
        all_feasible = True
        for d in range(1,21):
            x,y = ta**d,tb**d
            # Target light probabilities relative to unmixed light probabilities.
            g0,g1 = 1-a+a*x,1-b+b*y
            # The common channel has light-output probabilities u and v.
            v = (g1-g0)/(y-x)
            u = g0-x*v
            assert u+x*v == g0 and u+y*v == g1
            all_feasible &= (0 <= u <= 1 and 0 <= v <= 1)
            assert all_feasible == (g0 <= g1)
            tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification.")
    count = sum(check(k,n,a,b) for k in range(1,6) for n in range(k,9)
                for a,b in [(F(1,7),F(2,7)), (F(2,5),F(9,20))])
    print(f"Checked {count} matrix and parameter combinations, k=1..5 and k<=n<=8.")
    a,b = F(2,5),F(9,20)
    for m in range(1,101):
        p0,p1 = (F(counts((1,)*m,p)[1],p.denominator**m) for p in (a,b))
        slope = (p1-p0)/(b-a)
        assert 0 <= p0-a*slope <= p0+(1-a)*slope <= 1
    print("Verified binary channels through row weight 100.")
    print(f"Checked {pair_check()} two-atom channel conditions with gaps 1..20.")
