"""Exhaustive table checks of the two column constructions. Python 3, standard library."""
from collections import Counter
from itertools import product

POINTS = list(product(range(3), repeat=4))
I = range(len(POINTS))


def check(condition, *witness):
    if not condition:
        raise ValueError(witness)


def index(x, y, z, t):
    return (x % 3) * 27 + (y % 3) * 9 + (z % 3) * 3 + (t % 3)


def loop(p, q):
    x, y, z, t = p
    u, v, w, h = q
    d = x*v - y*u
    return index(x+u, y+v, z+w+x*d, t+h+z*(u+x)*d+w*(x*d+y*(1-x*x)-z))


def liu(p, q):
    """Liu, equations (1)–(3), with 2 written as -1 modulo 3."""
    x, y, z, t = p
    u, v, w, h = q
    f = y*u+x*v-y*u*u*v-x*u*v*v-x*y*y*u-x*x*y*v
    g = (z*v*v-y*v*w+y*z*v-y*y*w+y*u*v*v+y*u*u*v
         + y*y*u*v-y*y*u*u-x*y*v*v+x*y*u*v-x*y*y*v+x*y*y*u)
    return index(x+u, y+v, z+w+f, t+h+g)


def model(a, p, q):
    x, y, z, t = p
    u, v, w, h = q
    d = x*v-y*u
    return index(-x-u, -y-v, -z-w,
                 -t-h-d*d+(u*z-x*w)*d+a*(x*u*(x+u)-a*(x-u)**2)*(v-y)**2)


def label(k, p):
    a, b, c, _ = k
    x, y, z, t = p
    s = z+x*x*y+a*x*y-b*x*x
    r = (-a*a*y*y+a*a*y*z-a*b*x*z+(a*b-a*c)*x*y
         + (b*b+b*c+a*a*b*b)*x*x+(a*a-1)*b*x*x*y)
    return index(x, y, s, t+s*s-y*(1-x*x)*s+r)


def liu_label(k, p):
    a, b, c, _ = k
    x, y, z, t = p
    return index(x, y-b, z+b*(y+b)*(1-x*x)+a*(a-x)*(1-y*y),
                 t+b*b*x*x+a*b*x*y-((a+b)**2+c+b*x)*y*y)


def inverse(row):
    check(sorted(row) == list(I), "not a permutation", row)
    out = [None]*len(I)
    for x, y in enumerate(row):
        out[y] = x
    return out


def table(op):
    return [[op(x, y) for y in POINTS] for x in POINTS]


def check_rows(rows):
    inv = list(map(inverse, rows))
    for i, r in enumerate(rows):
        for j, opposite in enumerate(inv):
            if i >= j:
                continue
            p = [opposite[x] for x in r]
            check(all(x != p[x] and p[p[p[x]]] == x for x in I), "row quotient", i, j)
    return inv


def build_keys(op):
    square = table(op)
    columns = list(zip(*square))
    check(square[0] == list(I) == list(columns[0]), "unit")
    # Solve the divisions by inversion, without using the exponent law.
    left = check_rows(square)
    right = check_rows(columns)
    for k in I:
        rows = right[k]
        s = [[square[rows[x]][left[rows[y]][x]] for y in I] for x in I]
        for x, r in enumerate(s):
            check(r[x] == x, "idempotence", k, x)
            check(all(r[y] == s[y][x] and r[r[y]] == y for y in I), "Steiner", k, x)
        yield s


def isomorphism(source, target, perm):
    inverse(perm)
    for x, row in enumerate(source):
        actual = target[perm[x]]
        check(all(actual[perm[y]] == perm[row[y]] for y in I), "isomorphism", x)


def profile(s):
    counts = Counter()
    for i in I:
        for j in range(i):
            p = [s[i][x] for x in s[j]]
            counts[sum(p[p[p[x]]] == x for x in I)] += 1
    return counts


def check_defect(a, m):
    failures = 0
    for i, (x, y, _, _) in enumerate(POINTS):
        for j, (u, v, _, _) in enumerate(POINTS):
            left, right = m[i], m[j]
            for r, (s, b, _, _) in enumerate(POINTS):
                p = left[right[left[r]]]
                q = right[left[right[r]]]
                area = (u-x)*(b-y)-(v-y)*(s-x)
                check(p//3 == q//3 and (p-q-a*(u-x)*area**2) % 3 == 0,
                      "defect", a, i, j, r)
                failures += p != q
    check(failures == (236196 if a else 0), "failure count", a, failures)


def main():
    models = [table(lambda x, y: model(a, x, y)) for a in range(3)]
    for a, m in enumerate(models):
        check_defect(a, m)
    mirror = [index(-x, y, z, t) for x, y, z, t in POINTS]
    isomorphism(models[1], models[2], mirror)
    classes = Counter()
    for k, s in zip(POINTS, build_keys(loop)):
        a = k[0]
        isomorphism(models[a], s, [label(k, x) for x in POINTS])
        classes[a != 0] += 1
        if k in ((0, 0, 0, 0), (1, 0, 0, 0)):
            expected = {81: 3240} if not a else {27: 2187, 81: 1053}
            check(profile(s) == expected, "cube fixed points", k)
            print("Key", k, "fixed points of cubed relative rows and frequencies", expected)
    check(classes == {False: 27, True: 54}, "class sizes", classes)
    print("Column isomorphism and isotopy class sizes 27 and 54")
    zero = None
    seen = 0
    for k, s in zip(POINTS, build_keys(liu)):
        if zero is None:
            zero = s
        isomorphism(zero, s, [liu_label(k, x) for x in POINTS])
        seen += 1
    check(seen == 81, "Liu keys", seen)
    print("Liu column isomorphism class size 81")
    print("All table, division, label and defect checks passed.")


if __name__ == "__main__":
    main()
