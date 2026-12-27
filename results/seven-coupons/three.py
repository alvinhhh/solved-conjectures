"""Check the overlap table and all 35 cubed ordered input words."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import re


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


source = Path(__file__).with_name('FIRST.md').read_bytes()
digest = sha256(source).hexdigest()
rows = re.findall(r'^\| (\d{3}) \| (\d) \| (-?\d+) \| (-?\d+) \|$', source.decode(), re.M)
expected = {(abc, int(h)): (int(o), int(d)) for abc, h, o, d in rows}
require(len(expected) == len(rows) == 14)

points = frozenset(range(1, 8))
triples = [frozenset(t) for t in combinations(points, 3)]
def feature(x, y):
    a = len(x & y)
    inside = tuple(3 * (i in y) - a for i in sorted(x))
    outside = tuple(4 * (j in y) - len(y - x) for j in sorted(points - x))
    return a, inside, outside

def dot(v, w):
    return sum(s*t for s, t in zip(v, w))

features = {(x, y): feature(x, y) for x, y in product(triples, repeat=2)}
eta, A, I, J = (-1,0,1,1), (-9,-2,0,18), (0,2,3,0), (18,13,12,0)
def kernels(x, y, z):
    a, u, v = features[x, y]
    b, w, t = features[x, z]
    U, r = divmod(dot(u, w), 3)
    V, s = divmod(dot(v, t), 4)
    h = sum(i in y and i in z for i in x)
    require(r == s == 0 and U == 3*h-a*b and V == 4*(len(y & z)-h)-(3-a)*(3-b))
    o = 2916*eta[a]*eta[b]
    if a == b == 1:
        o += 729*(4*U+h*V)
    d = 4*A[a]*A[b]+96*I[a]*I[b]*U+5*J[a]*J[b]*V
    return o, d

counts = Counter()
for x, y, z in product(triples, repeat=3):
    h = len(x & y & z)
    abc = ''.join(map(str, sorted((len(x & y), len(y & z), len(z & x)))))
    key = abc, h
    # Use actual completion events and center each bound at its claimed optimum.
    o = 8748 if h else -2916
    d = -7776 if (x | y | z) == points else 3888
    for u, v, w in ((x,y,z), (y,z,x), (z,x,y)):
        ko, kd = kernels(u, v, w)
        o -= ko
        d -= kd
    require((o, d) == expected[key] and min(o, d) >= 0, (x, y, z, key, o, d))
    counts[key] += 1
require(counts.keys() == expected.keys() and sum(counts.values()) == 35**3)
print(digest, 'FIRST.md')
for k in sorted(counts):
    print(*k, *expected[k], counts[k])
print('PASS', len(counts), 'rows,', sum(counts.values()), 'ordered outcomes')
