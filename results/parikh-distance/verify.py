"""Check four-letter Parikh classes by deleting final letters."""
from collections import defaultdict
from functools import cache
from itertools import product

ABC = "abcd"
PATTERNS = tuple(ABC[i:j] for j in range(1, 5) for i in range(j))


def signature(w):
    counts = dict.fromkeys(PATTERNS, 0)
    counts[""] = 1
    for x in w:
        for p in PATTERNS:
            if p[-1] == x:
                counts[p] += counts[p[:-1]]
    return tuple(counts[p] for p in PATTERNS)


def full_class(target):
    """Recover every prefix by reversing the last-letter recurrence."""
    @cache
    def visit(state):
        if not any(state):
            return ("",)
        if min(state) < 0:
            return ()
        counts = dict(zip(PATTERNS, state))
        counts[""] = 1
        # Each occurrence uniquely specifies an occurrence of each piece.
        for p in PATTERNS:
            for i in range(1, len(p)):
                if counts[p] > counts[p[:i]] * counts[p[i:]]:
                    return ()
        result = []
        for x in ABC:
            if counts[x]:
                # A shorter prefix of a pattern ending in x never ends in x.
                previous = tuple(counts[p] - (counts[p[:-1]] if p[-1] == x else 0)
                                 for p in PATTERNS)
                result.extend(v + x for v in visit(previous))
        return tuple(result)

    words = visit(target)
    visit.cache_clear()
    return set(words)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check():
    small = defaultdict(set)
    for n in range(7):
        for letters in product(ABC, repeat=n):
            word = "".join(letters)
            small[signature(word)].add(word)
    for values, members in small.items():
        require(full_class(values) == members, values)
    print("Short words checked", sum(map(len, small.values())), "classes", len(small))

    for u in (*range(1, 51), 100, 1000):
        n = 2*u + 5
        w = "ba" + "b"*(u+3) + "ccd" + "c"*(2*u) + "b"*u + "abcdcc"
        v = "bbabcd" + "c"*u + "b"*(2*u) + "abb" + "c"*(u+3) + "dc"
        expected = dict(a=2, b=n, c=n, d=2, ab=n, cd=n,
                        bc=n*n-2*(u+1)**2, abc=n*n-2*(u+1)*(u+2),
                        bcd=n*n-2*(u+1)*(u+2), abcd=n*n-2*(u+2)**2)
        target = tuple(expected[p] for p in PATTERNS)
        require(signature(w) == target == signature(v), ("matrix", u))
        require(len(w) == len(v) == 4*u+14, ("length", u))
        require(v == w[::-1].translate(str.maketrans(ABC, ABC[::-1])), ("reversal", u))
        matches = [i+1 for i, (x, y) in enumerate(zip(w, v)) if x == y]
        first = [1, 4, u+6]
        require(matches == first + [len(w)+1-i for i in first[::-1]], ("distance", u))
        if u <= 5:
            require(full_class(target) == {w, v}, ("class", u))
            print("u", u, "length", len(w), "members", 2, "distance", len(w)-len(matches))
    print("All 52 signature and distance checks passed.")


if __name__ == "__main__":
    check()
