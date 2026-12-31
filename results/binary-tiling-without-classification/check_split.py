"""Check the split construction in SPLIT.md, using only Python 3.10+."""

from collections import Counter
from itertools import combinations, product


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def q(x):
    return int(x == 3)


def pack(i, h, k, p, t):
    return i | (h << 1) | (k << 3) | (p << 5) | (t << 7)


def unpack(x):
    return x & 1, x >> 1 & 3, x >> 3 & 3, x >> 5 & 3, x >> 7


def walsh(x):
    i, h, k, p, t = unpack(x)
    if t:
        return 4*(-1)**q(p)*((-1)**q(h) + (-1)**(i+q(k)))
    return 16*(p == 0)*((h == 0) + (-1)**i*(k == 0))


def elements(basis):
    a = [0]
    for v in basis:
        a += [u ^ v for u in a]
    return a


def spaces(n):
    for pivots in combinations(range(8), n):
        rows = []
        for j in pivots:
            free = (1 << r for r in range(j+1, 8) if r not in pivots)
            rows.append([(1 << j) ^ z for z in elements(free)])
        for basis in product(*rows):
            yield frozenset(elements(basis))


def cliques(support):
    def visit(stack, choices):
        if len(stack) == 8:
            yield frozenset(stack)
            return
        while len(stack) + len(choices) >= 8:
            first = choices.pop()
            yield from visit(stack + [first], {y for y in choices if first ^ y in support})
    yield from visit([0], support - {0})


def differences(A):
    return {x ^ y for x in A for y in A}


def main():
    U = set(range(256))
    D = range(4)
    B = {pack(0, h, 0, z, q(h) ^ q(z)) for h in D for z in D}
    B |= {pack(1, 0, k, z, q(k) ^ q(z)) for k in D for z in D}
    check(len(B) == 32, "wrong size")
    W = [sum((-1)**((x & y).bit_count() % 2) for y in B) for x in range(256)]
    check(all(W[x] == walsh(x) for x in U), "Walsh formula")
    check(Counter(map(abs, W)) == {0: 179, 8: 64, 16: 12, 32: 1}, "profile")
    S = {x for x in U if W[x]}
    for x in U:
        if abs(W[x]) == 16:
            cut = {y for y in B if W[x]*(-1)**((x & y).bit_count() % 2) < 0}
            check(len(cut) == 8 and len(differences(cut)) > 8, ("affine cut", x))
    print("256 signed coefficients and 12 nonaffine cuts")

    common = list(cliques(S))
    check(len(common) == len(set(common)) == 32, "normalized complements")
    check(len({frozenset(x ^ y for x in T) for y in U for T in common}) == 1024,
          "all complements")
    print("32 normalized and 1024 distinct translates")

    linear = set()
    count = 0
    for A in spaces(5):
        count += 1
        if not (A & S) - {0}:
            linear.add(A)
    mixed = {A for A in linear if max(A) >= 128}
    check(count == 97155 and len(linear) == 120 and len(mixed) == 24,
          (count, len(linear), len(mixed)))
    check(set().union(*linear) == (U - S) | {0}, "difference coverage")
    print("97155 five-spaces, 96 single-parity and 24 mixed linear partners")

    # Four mixed graphs with M the identity. Each odd translate uses k=h+d.
    four = [A for A in mixed if all(h == k for x in A
                                    for i, h, k, p, t in [unpack(x)] if not t)]
    check(len(four) == 4, "four mixed spaces")
    powers = ((0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    pure = [frozenset(pack(i, h, a[h], p, 0)
                      for i in range(2) for h in D for p in D)
            for a in powers[1:]]
    check(set(pure) <= linear, "linear pure examples")
    fifth = {pack(i, h, powers[p % 3][h], p, 0)
             for i in range(2) for h in D for p in D}
    check(len(fifth) == 32 and differences(fifth) & S == {0}, "fifth partner")
    five_union = set().union(*four, differences(fifth))
    six_union = set().union(*four, *pure)

    singles = set()
    count = 0
    for T in spaces(3):
        count += 1
        check(T - S, ("supported three-space", T))
        check((T & five_union) - {0} and (T & six_union) - {0}, ("missed", T))
        if len(T - S) == 1:
            singles.update(T - S)
    check(count == 97155, count)
    check((set(range(128, 256)) - S) <= singles, "necessary odd points")
    print("97155 three-spaces, both upper bounds and every odd witness")


if __name__ == "__main__":
    main()
