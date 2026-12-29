#!/usr/bin/env python3
"""Exact word tests for the two examples. Run with Python 3.10 or newer."""

from itertools import product


def require(c, why):
    if not c:
        raise ValueError(why)


def words(alphabet, k):
    for n in range(1, k + 1):
        for row in product(alphabet, repeat=n):
            yield ''.join(row)


def glide(w):
    # Count signed horizontal steps at the current height.
    n = z = 0
    for t in w:
        if t == 'c':
            n += 1
        else:
            z += (-1)**n
    return n, z


def glide_product(x, y):
    n, z = x
    m, w = y
    return n + m, z + (-1)**n * w


def normal(n, z):
    if z >= 0:
        return 't'*z + 'c'*n
    return 'c' + 't'*(-z) + 'c'*(n - 1)


def first():
    forms = {}
    count = 0
    for w in words("tc", 12):
        n, z = glide(w)
        require(n > 0 or z > 0, "closure")
        r = normal(n, z)
        require(glide(r) == (n, z) and len(r) <= len(w), "normal form")
        require(forms.setdefault(r, (n, z)) == (n, z), "normal form collision")
        count += 1
    values = set(forms.values())
    for x in values:
        left = {glide_product(x, y) for y in values}
        right = {glide_product(y, x) for y in values}
        require(len(left) == len(right) == len(values), "cancellation")
        require(x not in right and x not in left, "fixed point")
    require(glide("tct") == glide("c"), "instability equality")
    require(glide("ct") == (1, -1) and glide("tc") == (1, 1), "inequality")
    print("glide words:", count, "distinct forms:", len(values))


def action(w):
    # Normal form Q^u P^v of a composition of successors and predecessors.
    u = v = 0
    for letter in reversed(w):
        if letter == "A":
            u += 2
        elif u:
            u -= 1
        else:
            v += 1
    return u, v


def record(w):
    k = sum(c == d == "A" for c, d in zip(w, w[1:]))
    return w[0], w[-1], bool(k), k or 2*len(w) - 1, action(w)


def join(x, y):
    a, b, high_x, i, (u, v) = x
    c, d, high_y, j, (r, s) = y
    k = high_x*i + high_y*j + int(b == c == 'A')
    act = u + max(0, r-v), s + max(0, v-r)
    return a, d, bool(k), k or i+j+1, act


def second():
    splits = count = 0
    for w in words("AB", 10):
        x = record(w)
        count += 1
        require(record(w+w) == join(x, x) != x, "square")
        for i in range(1, len(w)):
            require(join(record(w[:i]), record(w[i:])) == x, "product")
            splits += 1
        u, v = x[-1]
        for n in range(2*len(w)+2):
            t = n
            for letter in reversed(w):
                t = t+2 if letter == "A" else max(0, t-1)
            require(t == u + max(0, n-v), "action")
    q, p, y = "BA", "BBBA", "BBBBAA"
    x = q+y+p
    cut = q+p
    require(record(x) != record(y), "distinct endpoints")
    require(record(x)[-1] == (1, 1) and record(y)[-1] == (0, 0), "actions")
    equations = [
        (p+y, y+p), (q+y, y+q), (p+q+y, y),
        (cut+x, x), (cut+y, x), (x+cut, x), (y+cut, x),
        (x+q, q+y), (y+p, p+x), (p+x+q, y), (q+y+p, x)
    ]
    for left, right in equations:
        require(record(left) == record(right), f"failed {left} = {right}")
    print("binary words:", count, "splits:", splits, "witness equations:", len(equations))
    print("x =", record(x))
    print("y =", record(y))


if __name__ == "__main__":
    first()
    second()
    print("PASS: word checks only. The general assertions require proof.")
