"""Exact arithmetic and word checks for the normalized total run length."""
from collections import Counter
from itertools import product


def check(ok, detail=None):
    if not ok:
        raise ArithmeticError(detail)


def sub(a, b):
    return max(0, a-b)


def tri(t):
    return t*(t+1)


def T(n):
    return 20*(sub(n, 3)+sub(n, 9)) + sub(n, 8)**2


def direct(n):
    N = n+2
    H = max(2, 2*(N//7)-3)
    base = sum(min(H, max(2, 2*d-1)) for d in range(1, n))
    excess = sum((N//(p+1)-1)*sub(2*p-1, H) for p in range(2, n//2+1))
    return base, excess


def grouped(n):
    N = n+2
    h = N//7
    if h < 3:
        return 2*(n-1), sum((N//k-2)**2 for k in range(2, N//3+1))
    base = 2+(n-2)*(2*h-3) - (h-3)*(h-2)
    return base, sum(tri(N//k-h) for k in range(2, 7))


def gap(n):
    return 10*n*n - 20*sum(direct(n)) - T(n)


def finite():
    for t in range(10):
        check(20*sub(t, 5)+sub(t, 10)**2 <= t*t)
    rows = [(n, *direct(n), T(n), gap(n)) for n in range(1, 33)]
    check([n for n, *_, g in rows if g <= 0] == [2, 4])
    check(gap(2) == gap(4) == 0)
    check([g for *_, g in rows] == [
        10, 0, 10, 0, 30, 20, 70, 60, 169, 56, 181, 144, 185, 84, 281, 76,
        309, 100, 229, 176, 461, 44, 285, 224, 341, 156, 509, 80, 469, 236, 381, 304
    ], rows)
    print('n base excess T gap')
    for row in rows:
        print(*row)


# Compute the polynomial identity formally over Z[x,r].
# Coefficient (i,j) multiplies x^i r^j. No interpolation or sampled proof.
def poly(c, x=0, r=0):
    return {(0, 0): c, (1, 0): x, (0, 1): r}


def mul(A, B):
    result = Counter()
    for ((i, j), a), ((k, l), b) in product(A.items(), B.items()):
        result[i+k, j+l] += a*b
    return result


def check_identity():
    n = poly(33, 7, 1)
    D = Counter()

    def add(w, A):
        for ij, a in A.items():
            D[ij] += w*a

    # 180*(10n^2 - T) - 3600*(2 + (n-2)H - (h-3)(h-2))
    add(1800, mul(n, n))
    add(-3600, poly(54, 14, 2))
    add(-180, mul(poly(25, 7, 1), poly(25, 7, 1)))
    add(-3600, poly(2))
    add(-3600, mul(poly(31, 7, 1), poly(7, 2)))
    add(3600, mul(poly(2, 1), poly(3, 1)))
    for k in range(2, 7):
        check(3600 % (k*k) == 0)
        a = 7-k
        add(-(3600//(k*k)), mul(poly(5*a, a, 1), poly(5*a+k, a, 1)))
    print('Tail polynomial coefficients', dict(D))
    add(-1, poly(1711, 2050, 0))
    add(-979, mul(poly(0, 1), poly(0, 1)))
    add(-1154, mul(poly(0, 1), poly(0, 0, 1)))
    add(-149, mul(poly(0, 0, 1), poly(6, 0, -1)))
    add(-344, poly(6, 0, -1))
    check(all(a == 0 for a in D.values()), D)


def stress():
    for n in range(1, 1025):
        check(direct(n) == grouped(n), n)
        check(gap(n) > 0 or n in (2, 4), n)
        # Count by start using the arithmetic surrogate, versus by root rank.
        by_start = sum(int(L >= 4) + int(L >= 10) + sub(L, 4)//10
                       for L in range(1, n+1))
        by_rank = sub(n, 3) + sub(n, 9) + sum(sub(n, 13+10*i) for i in range(n//10+1))
        check(by_start == by_rank and 20*by_rank <= T(n), n)
        if n < 33:
            continue
        h, r = divmod(n+2, 7)
        x = h-5
        lo = 1711+2050*x+979*x*x+1154*x*r+149*r*(6-r)+344*(6-r)
        check(180*gap(n) >= lo > 0, n)
    # Exercise each residue with h much larger than a machine word.
    for h in (5, 6, 10**30+1):
        for r in range(7):
            n = 7*h+r-2
            check(10*n*n > 20*sum(grouped(n))+T(n))
    print('Checks passed')


def patterns(n, w=(), largest=-1):
    """Use consecutive labels in first-appearance order."""
    if len(w) == n:
        yield w
        return
    for letter in range(largest + 2):
        yield from patterns(n, w + (letter,), max(largest, letter))


def intervals(w):
    # Find all least periods by comparing slices. Test each possible
    # one-letter extension separately at that period.
    n = len(w)
    for a in range(n):
        for b in range(a + 2, n + 1):
            p = next(t for t in range(1, b - a + 1)
                     if w[a:b-t] == w[a+t:b])
            if 2 * p > b - a:
                continue
            if a and w[a-1:b-p] == w[a-1+p:b]:
                continue
            if b < n and w[a:b+1-p] == w[a+p:b+1]:
                continue
            yield a, b, p


def check_word(w):
    n = len(w)
    runs = list(intervals(w))
    suffixes = [w[i:] for i in range(n+1)]
    equal = {i for i in range(1, n) if w[i-1] == w[i]}
    marks = set()
    windows = set()
    total = sum(b-a for a, b, _ in runs)
    for a, b, p in runs:
        if p == 1:
            continue
        orient = min if suffixes[a+p] < suffixes[a] else max
        i = orient(range(a, a+p+1), key=suffixes.__getitem__)
        check(a < i <= n-p and i not in marks and i not in equal, (w, a, b, p))
        marks.add(i)
        first_drop = next(j for j in range(1, n-i+1)
                          if orient(suffixes[i], suffixes[i+j]) == suffixes[i+j])
        check(first_drop == p, (w, i, p))
        for j in range(a, b-2*p+1):
            root = w[j:j+p]
            check(root == w[j+p:j+2*p], (w, j, p))
            check(all(root != root[t:]+root[:t] for t in range(1, p)), (w, j, p))
            check((j, p) not in windows, (w, j, p))
            windows.add((j, p))
    for j in range(n):
        roots = sorted(p for start, p in windows if start == j)
        check(len(roots) < 2 or roots[1] >= 5, (w, j))
        for a, b, c in zip(roots, roots[1:], roots[2:]):
            check(a+b <= c, (w, j, a, b, c))
    costs = 2*len(equal) + sum(2*p-1 for _, _, p in runs if p > 1)
    check(total <= costs + len(windows) and costs <= sum(direct(n)), w)
    check(20*len(windows) <= T(n) and 2*total <= n*n, w)
    check((2*total == n*n) == (n == 2 and w[0] == w[1]), w)
    return total


def words():
    counts = []
    for n in range(1, 9):
        values = [check_word(w) for w in patterns(n)]
        counts.append(len(values))
    check(counts == [1, 2, 5, 15, 52, 203, 877, 4140], counts)
    print("Equality patterns through length eight", sum(counts))


if __name__ == '__main__':
    finite()
    check_identity()
    words()
    stress()
