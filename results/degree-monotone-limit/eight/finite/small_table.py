"""Check the partition, block arithmetic, and exclusions in SMALL.md."""
from collections import Counter


def require(test, *details):
    if not test:
        raise ValueError(details)


# (L, first, last, offset above C).
ranges = (
    (-1, 145, 152, 1), (0, 35, 154, 0), (1, 37, 156, 1),
    (2, 39, 130, 1), (2, 137, 151, 0),
    (3, 34, 118, 1), (3, 125, 153, 0),
    (4, 36, 155, 0), (5, 38, 150, 0), (6, 40, 138, 0),
)
blocks = [(21,30), (28,40), (35,50), (36,52), (43,62), (50,72),
          (38,55), (45,65), (52,75), (40,58), (47,68), (54,78), (61,88), (68,98)]
blocks.extend((130+7*v,186+10*v) for v in range(1, 4))
blocks.extend((104+7*r,149+10*r) for r in range(3, 8))
best = [0]+[1000]*156
for n in range(1, 157):
    for m,e in blocks:
        if m <= n:
            best[n] = min(best[n], best[n-m]+e)

seen = {}
for L, first, last, offset in ranges:
    require((last-first) % 7 == 0, L, first, last)
    for n in range(first,last+1,7):
        c = (1025*n+717)//718
        a = 718*c-1025*n
        require(n not in seen and L == 7*c-10*n and 7*a == 5*n+718*L, n)
        seen[n] = offset
        require((a < (0,136,252,168,84)[a%5]) == (L == -1), n)
        require((best[n] == c) == (offset == 0) and best[n] >= c, n, c, best[n])
        if offset == 1 and L in (1,2,3):
            require(2*c <= 3*n-4 and 12*a <= (2964,3576,4704)[L-1], n)
            if L == 1:
                require(a <= 214 and a%5 == 4, n, a)
                v = (a-84)//5
                require(0 <= v <= 26 and n == 7*v-26 and n <= 6*v, n, v)
                require((a == 214) == (n == 156), n)

require(sorted(seen) == list(range(34,157)), seen)
totals = Counter(seen.values())
require(totals == {0:76, 1:47}, totals)
print("Orders 34..156:", totals[0], "at C,", totals[1], "at C+1")
