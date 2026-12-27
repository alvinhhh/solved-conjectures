"""Check the two overpartition identities by sparse reduction modulo three."""
from collections import Counter
from itertools import product
from math import comb
from functools import lru_cache

def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def clean(p):
    return {a: c % 3 for a, c in p.items() if c % 3}

def add(p, q, s=1):
    r = Counter(p)
    for a, c in q.items():
        r[a] += s*c
    return clean(r)

def shift(a, i, x, y):
    b = list(a)
    b[i] += x
    b[i+1] += y
    return tuple(b)

def wt(a):
    return sum(x << i for i, x in enumerate(a))

def section(p, D):
    out = Counter()
    for a, c in p.items():
        v, b = a, []
        for i in range(6):
            j = (-v[i]) % 3
            b.append(j)
            v = shift(v, i, j, -2*j)
        require(all(x % 3 == 0 for x in v), ("cube exponents", a))
        K = tuple(x//3 for x in v)
        for r in product(*(range(j+1) for j in b)):
            if (wt(K)+wt(r)) % 3 != D:
                continue
            v, w = K, c
            for i, (j, k) in enumerate(zip(b, r)):
                w *= comb(j, k)
                v = shift(v, i, 5*k-3*(j-k), -2*k+6*(j-k))
            out[v] += w
    return clean(out)

# A key 32*n + mask stands for u5^n times the squarefree product in mask.
@lru_cache(None)
def times(i, a):
    if i == 5:
        return ((a+32, 1),)
    bit = 1 << i
    if not (a & bit):
        return ((a+bit, 1),)
    t = times(i+1, a-bit)
    return t + tuple((k, -v*w) for j, v in t for k, w in times(i+1, j))

def mul(p, i, n):
    for _ in range(n):
        q = Counter()
        for a, c in p.items():
            for b, e in times(i, a):
                q[b] += c*e
        p = clean(q)
    return p

def monomial(exponents):
    p = {0: 1}
    for i, n in enumerate(exponents):
        require(n >= 0, ("negative exponent", i, n))
        j = max(0, i-1)
        p = mul(p, j, (4 if i else 2)*n)
        for _ in range((1 if i else 2)*n):
            p = add(p, mul(p, j, 2), -1)
    return p

def fourth(p):
    out = Counter()
    for mask in range(32):
        q = p
        for i in range(5):
            if mask & (1 << i):
                q = mul(q, i, 3)
        for a, c in p.items():
            if a % 32 == mask:
                for b, v in q.items():
                    out[b + 3*(a-mask)] += c*v
    return clean(out)



def verify(k, digit, ref, support, expected):
    p = {shift((1, -2, 0, 0, 0, 0, 0), k, -1, 2): 1}
    sizes = []
    for d in (0, 0, digit):
        p = section(p, d)
        sizes.append(len(p))
    require(sizes == support, ("support", k, sizes))
    require(all((i-j) % 8 == 0 for a in p for i,j in zip(a,ref)), "exponent classes")
    terms = {tuple((i-j)//8 for i,j in zip(a,ref)): c for a,c in p.items()}
    powers = tuple(-min(0, min(col)) for col in zip(*terms))
    require(powers == expected, ("denominator", powers))
    reduced = {}
    for a, c in terms.items():
        term = monomial([x+y for x, y in zip(a, powers)])
        reduced = add(reduced, term, c)
    print("ell =", 2**k, "section sizes =", sizes, "reduced support =", len(reduced))
    if k == 4:
        require(not reduced, "nonzero first dissection")
    else:
        require(len(reduced) == 347, "remainder size")
        denominator = monomial(powers)
        g = mul(fourth(reduced), 5, 9)
        target = fourth(denominator)
        require(len(target) == 712, "denominator size")
        require(add(g, mul(g, 1, 3), -1) == target, "fourth powers")
        require(add(g, mul(g, 1, 3)) != target, "sign control")
        require([(wt(a),c) for a,c in p.items() if wt(a) <= 15] == [(15,1)], "leading term")


if __name__ == "__main__":
    verify(4, 2, (-5,10,0,0,21,-2,0), [2,37,97], (0,2,1,1,4,0,0))
    verify(5, 0, (-5,10,0,0,0,-3,6), [2,37,177], (0,2,1,1,1,1,1))
    print("Passed both polynomial identities and the opposite-sign control.")
