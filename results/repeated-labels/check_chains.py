"""Finite checks of the two path constructions in PROOF.md."""
from itertools import combinations, product
from math import comb


def check(condition):
    if not condition:
        raise ValueError("failed path or counting invariant")


def subsets(letters):
    for size in range(len(letters) + 1):
        yield from combinations(letters, size)


def chains(letters):
    if not letters:
        yield [()]
        return
    last = letters[-1:]
    for old in chains(letters[:-1]):
        yield old + [old[-1] + last]
        if len(old) > 1:
            yield [s + last for s in old[:-1]]


def permutation(chain, core):
    order = ()
    for s in chain + [core]:
        order += tuple(i for i in s if i not in order)
    for s in chain:
        check(set(order[:len(s)]) == set(s))
    return order


def edges(start, moves):
    seen = {start}
    v = start
    for label in moves:
        yield v, label
        j = v.index(label)
        v = (label,) + v[:j] + v[j+1:]
        check(v not in seen)
        seen.add(v)
    check(set(v[:len(set(moves))]) == set(moves))


def orientation(core, other):
    p, k = len(core), len(other)
    partition = list(chains(core))
    check(len(partition) == comb(p, p // 2))
    check(sorted(s for chain in partition for s in chain) == sorted(subsets(core)))
    graph = set()
    requests = set()
    for chain in partition:
        a = permutation(chain, core)
        for s in chain:
            prefix, rest = a[:len(s)], a[len(s):]
            for x in s:
                start = rest + other + tuple(i for i in prefix if i != x) + (x,)
                lead = (() if x == prefix[-1] else (x,)) + prefix[::-1]
                for t in subsets(other):
                    word = lead + t
                    check(word[0] == x and set(word) == set(s + t))
                    check(len(set(word[1:])) == len(word) - 1)
                    for j, edge in enumerate(edges(start, word)):
                        if j == len(lead):
                            check(edge[0] == a + other)
                        graph.add(edge)
                    requests.add((frozenset(word), x))
    bill = sum(comb(p, r) * (r * (r + 1) - 1) for r in range(1, p + 1))
    bill += len(partition) * (2**k - 1)
    check(len(graph) <= bill)
    return requests, graph, bill


def split(d):
    letters = tuple(range(d))
    a, b = letters[:d//2], letters[d//2:]
    u, g, left = orientation(a, b)
    v, f, right = orientation(b, a)
    check(len(u | v) == d * 2**(d-1))
    total = left + right
    if d == 14:
        check(len(g | f) <= total == 13116 < 4 * comb(14, 7) == 13728)
    print("dimension", d, "requests", len(u | v), "edges", len(g | f), "bound", total)


def grouped(p, k, n, rotation):
    """Check edge sharing for a single core chain and n nonempty groups."""
    core = tuple(range(p))
    group_letters = tuple(range(p, p + k*n))
    choices = [list(subsets(group_letters[j:j+k]))[1:] for j in range(0, k*n, k)]
    initial, middle, final = {}, {}, {}
    count = 0
    for groups in product(*choices):
        reserved = tuple(t[(sum(t) + rotation) % len(t)] for t in groups)
        s = tuple(i for t in groups for i in t if i not in reserved)
        for r in range(1, p):
            ordinary = core[:r][::-1] + s + reserved[::-1]
            for x in ordinary:
                y = core[r-1] if x == reserved[0] else x
                extra = int(y != core[r-1])
                word = (y,) * extra + ordinary
                start = (core[r:] + tuple(i for i in group_letters if i not in s and i != y)
                         + tuple(i for i in core[:r] + s if i != y) + (y,))
                check(sorted(start) == list(core + group_letters))
                check(set(word) == set(ordinary) and x in (word[0], word[-1]))
                check(len(set(word[1:])) == len(word) - 1)
                for j, edge in enumerate(edges(start, word)):
                    remaining = len(word) - j
                    if remaining > n:
                        key = r, s, y, j - extra
                        check(initial.setdefault(key, edge) == edge)
                    elif remaining == 1:
                        check(final.setdefault(groups, edge) == edge)
                    else:
                        pending = y if y in reserved[1:remaining] else None
                        key = r, s, groups[remaining-1:], pending
                        check(middle.setdefault(key, edge) == edge)
                count += 1
    check(len(final) == (2**k - 1)**n)
    return count


if __name__ == "__main__":
    for dimension in (*range(4, 11), 14):
        split(dimension)
    cases = [(4, 2, 3), (3, 3, 3), (3, 2, 4), (4, 1, 10)]
    print("grouped paths", sum(grouped(*case, rotation) for case in cases for rotation in (0, 1)))
