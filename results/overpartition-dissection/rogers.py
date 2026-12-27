"""Rogers-Ramanujan 5-dissection reduced by three degree-two modular equations."""
from collections import Counter
from functools import lru_cache
from math import comb


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def trim(p):
    return {k: x % 5 for k,x in p.items() if x % 5}


@lru_cache(None)
def powers(k):
    """S(u)^k for S(u) = 1/u - 1 - u over the field of five elements."""
    p = Counter()
    for i in range(k+1):
        for j in range(k-i+1):
            p[j-i] += (-1 if (k-i) % 2 else 1)*comb(k,i)*comb(k-i,j)
    return trim(p)


@lru_cache(None)
def reduce_u(n):
    """u^n as a Laurent polynomial in v with degree at most two in u."""
    if 0 <= n < 3:
        return {(n,0):1}
    p = Counter()
    if n >= 3:
        shifts = [(-3, -1, 1), (-1, -2, -1), (-2, 1, -1)]
    else:
        shifts = [(2, -1, 1), (3, 1, 1), (1, 2, 1)]
    for delta, power, c in shifts:
        for (i,j), t in reduce_u(n+delta).items():
            p[i,j+power] += c*t
    return trim(p)


@lru_cache(None)
def corridor(n):
    """Use the quadratic relation for three consecutive arguments."""
    if n in (0,1):
        return {(n,0,0):1}
    p=Counter()
    if n>=2:
        terms=[(-1,0,-1,1),(-1,-2,0,-1),(-2,-1,1,1)]
    else:
        terms=[(2,1,-1,1),(1,-1,-1,1),(1,1,-2,-1)]
    for t,b,c,s in terms:
        for (i,j,k),m in corridor(n+t).items():
            p[i,j+b,k+c]+=s*m
    return trim(p)


def normal(p):
    """Reduce variables zero and one quadratically, then variable two cubically."""
    for i in range(3):
        q=Counter()
        for a, c in p.items():
            if i==2:
                for (r,j),t in reduce_u(a[i]).items():
                    b=a[:i]+(r,a[i+1]+j)
                    q[b]+=c*t
            else:
                for (r,j,k),t in corridor(a[i]).items():
                    b=a[:i]+(r,a[i+1]+j,a[i+2]+k)+a[i+3:]
                    q[b]+=c*t
        p=trim(q)
    return p

def factor(i, e):
    return {tuple(x if j==i else 0 for j in range(4)):c for x,c in powers(e).items()}


def combine(p, q):
    d=Counter()
    for (a,b,c,e),x in p.items():
        for (i,j,k,l),y in q.items():
            d[a+i,b+j,c+k,e+l]+=x*y
    return trim(d)


def expand(v):
    out={(0,0,0,0):1}
    for i,n in enumerate(v):
        out=combine(out,factor(i,n))
    return out


def weight(a):
    return sum(x * 2**i for i, x in enumerate(a))


def fifth(p):
    return {tuple(5*j for j in a): c for a, c in p.items()}


def run():
    full = expand((3, 1, 1, 4))
    section = {a: c for a, c in full.items() if weight(a) % 5 == 0}
    low = min(map(weight, section))
    first = [c for a, c in section.items() if weight(a) == low]
    check(low == -40 and first == [2], "leading term")
    square = normal(combine(section, section))
    lhs = normal(combine(square, fifth(square)))
    rhs = normal(fifth(expand((6, 3, 1, 10))))
    check(lhs == rhs and len(lhs) == 1339, "twelfth powers")
    check(lhs != normal(fifth(expand((6, 3, 1, 9)))), "altered exponent")
    print("Laurent monomials before and after selection", len(full), len(section))
    print("Least weight and coefficient", low, first[0])
    print("Reduced twelfth powers agree in all", len(lhs), "terms")


if __name__ == "__main__":
    run()
