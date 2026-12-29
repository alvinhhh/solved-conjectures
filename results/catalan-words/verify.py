"""Direct classical pattern tests, inverse checks and exact counts for sizes 0 to 10."""
from collections import Counter, defaultdict, deque
from itertools import combinations, groupby, product
from math import comb, prod

from peaks import encode, cross_check


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def classes(words):
    """Compare each triple in the original word without a recursive avoidance test."""
    result = {p: set() for p in ("101", "120", "001", "012", "102", "201")}
    for w in words:
        seen = set()
        for a, b, c in combinations(w, 3):
            if b < a == c:
                seen.add("101")
            elif c < a < b:
                seen.add("120")
            elif a == b < c:
                seen.add("001")
            elif a < b < c:
                seen.add("012")
            elif b < a < c:
                seen.add("102")
            elif b < c < a:
                seen.add("201")
        for p in result.keys() - seen:
            result[p].add(w)
    return result


def bottom_counts(w):
    counter = Counter(b for a, b in zip(w, w[1:]) if b < a)
    return tuple(counter[i] for i in range(max(w, default=0)))


def descents(w):
    return sum(a > b for a, b in zip(w, w[1:]))


def binary_image(w):
    if not w:
        return ()
    return tuple(a for i in range(max(w) + 1)
                 for a in (0,) + (1,) * (w.count(i) - 1))


def binary_inverse(w):
    if not w:
        return ()
    blocks = []
    for a in w:
        if a == 0:
            blocks.append(0)
        else:
            blocks[-1] += 1
    return (tuple(range(len(blocks)))
            + tuple(i for i in reversed(range(len(blocks)))
                    for _ in range(blocks[i])))


def first_return(w):
    end = next((i for i in range(1, len(w)) if w[i] == 0), len(w))
    return tuple(a - 1 for a in w[1:end]), w[end:]


def recursive_image(w):
    if not w:
        return ()
    u, v = first_return(w)
    if not u:
        return (0,) + recursive_image(v)
    if not v:
        return (0,) + higher(recursive_image(u))
    require(all(a == 0 for a in v), w)
    return (0,) + (1,) * len(v) + recursive_image(u)


def recursive_inverse(w):
    if not w:
        return ()
    u, v = first_return(w)
    if not u:
        return (0,) + recursive_inverse(v)
    if not v:
        return (0,) + higher(recursive_inverse(u))
    require(all(a == 0 for a in u), w)
    return ((0,) + higher(recursive_inverse(v))
            + (0,) * len(u))


def higher(w):
    return tuple(a + 1 for a in w)


def forward(w):
    if len(w) < 2:
        return w
    left, tail = first_return(w)
    q, r = divmod(len(tail), 2)
    require(tail == (0, 1)*q + (0,)*r and left, w)
    return (0, 1)*q + (0,) + higher(forward(left)) + (0,)*r


def backward(w):
    if len(w) < 2:
        return w
    q = 0
    while len(w) > 3 and w[:4] == (0, 1, 0, 1):
        w = w[2:]
        q += 1
    left, tail = first_return(w)
    require(left and tail in ((), (0,)), w, tail)
    return (0,) + higher(backward(left)) + (0, 1)*q + tail


def skeleton(w):
    return tuple(x for x, _ in groupby(w))


def runs(w):
    data = defaultdict(list)
    for x, g in groupby(w):
        data[x].append(len(tuple(g)))
    return tuple(tuple(data[i]) for i in range(max(w, default=-1)+1))


def expand(w, f):
    queues = [deque(r) for r in runs(w)]
    answer = tuple(x for x in f(skeleton(w)) for _ in range(queues[x].popleft()))
    require(all(not q for q in queues), w, answer)
    return answer


def content(w):
    c = Counter(w)
    return tuple(c[i] for i in range(len(c)))


def compositions(n):
    if not n:
        yield ()
        return
    for head in range(1, n+1):
        for tail in compositions(n-head):
            yield (head,) + tail


def formula(a, d):
    ds = (0,) + d + (0,)
    return prod(comb(c-1 + (ds[i] > 0), ds[i] + ds[i+1]) for i, c in enumerate(a))


def theoretical(n):
    for a in compositions(n):
        ranges = [range(min(a[j]-1, a[j+1])+1) for j in range(len(a)-1)]
        for d in product(*ranges):
            count = formula(a, d)
            if count:
                yield (a, d), count


def check(n, words):
    C = classes(words)
    for p, q, image, inverse in (
        ("001", "012", binary_image, binary_inverse),
        ("101", "120", recursive_image, recursive_inverse),
        ("102", "201", lambda w: expand(w, forward), lambda w: expand(w, backward)),
    ):
        for source, target, f, g in ((p, q, image, inverse), (q, p, inverse, image)):
            for w in C[source]:
                v = f(w)
                require(v in C[target] and len(v) == n, source, w, v)
                require(descents(w) == descents(v) and g(v) == w, source, w, v)
                if source == "120" and w:
                    cross_check(w, encode(w), v)
                if p == "102":
                    require(runs(v) == runs(w), w, v, runs(w), runs(v))
                    require(bottom_counts(v) == bottom_counts(w), w, v)
    expected = dict(theoretical(n))
    for p in ("102", "201"):
        actual = Counter((content(w), bottom_counts(w)) for w in C[p])
        if actual != expected:
            raise ValueError((p, n, next(iter(actual.items() ^ expected.items()))))
    print(n, len(words), len(C["101"]), len(C["001"]), len(C["102"]), len(expected))


if __name__ == "__main__":
    print("length Catalan 101/120 001/012 102/201 content_bottom_profiles")
    words = [()]
    for n in range(11):
        require(len(words) == comb(2*n, n)//(n+1), n)
        check(n, words)
        if n != 10:
            words = [w + (a,) for w in words for a in range(w[-1]+2 if w else 1)]
