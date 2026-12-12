"""Test the y = 1 identity on all labelled interval greedoids of size at most four."""
from collections import Counter
from itertools import combinations


def subsets(ground):
    for k in range(len(ground) + 1):
        for items in combinations(ground, k):
            yield frozenset(items)


def is_interval_greedoid(ground, feasible):
    # The enumeration always includes the empty set.
    for large in feasible:
        for small in feasible:
            if len(large) > len(small) and not any(
                    small | {e} in feasible for e in large - small):
                return False
    for e in ground:
        additions = {a for a in feasible if e not in a and a | {e} in feasible}
        for b in feasible:
            if e in b or b in additions:
                continue
            if any(a < b for a in additions) and any(b < c for c in additions):
                return False
    return True


def check(ground, feasible):
    rank = max(map(len, feasible))
    left = Counter(rank - len(a) for a in feasible)
    right = Counter()
    for a in subsets(ground):
        restriction = [u for u in feasible if u <= a]
        r = max(map(len, restriction))
        weight = sum((-1) ** (r - len(u)) for u in restriction)
        # Compare the actual feasible families for every choice of basis.
        minors = {frozenset(v for v in subsets(ground - a) if b | v in feasible)
                  for b in restriction if len(b) == r}
        if len(minors) != 1:
            raise ValueError(("basis dependence", ground, feasible, a))
        minor = minors.pop()
        total = max(map(len, minor))
        for v in subsets(ground - a):
            local = max(len(u) for u in minor if u <= v)
            right[total - local] += weight * (-1) ** (len(v) - local)
    hereditary = all(u in feasible for a in feasible for u in subsets(a))
    # Counters use coefficient indices in the basis (x - 1)^i.
    if (left == right) != hereditary:
        raise ValueError(("identity mismatch", ground, feasible, left, right))
    return hereditary


def main():
    tested = intervals = matroids = 0
    for n in range(5):
        ground = frozenset(range(n))
        nonempty = list(subsets(ground))[1:]
        for selection in subsets(nonempty):
            feasible = selection | {frozenset()}
            tested += 1
            if is_interval_greedoid(ground, feasible):
                intervals += 1
                matroids += check(ground, feasible)
    if (tested, intervals, matroids) != (32907, 1804, 92):
        raise ValueError((tested, intervals, matroids))
    print(f"Checked {tested} families, {intervals} interval greedoids, {matroids} matroids.")


if __name__ == "__main__":
    main()
