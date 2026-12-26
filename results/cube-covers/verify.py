"""Small, dependency-free check for n=5, r=2. Run with Python 3.10+.

Use the two counting facts in Section 1 and the existence of an adjacent
pair of centers. Generate the possible individual colors on a four-cube
without assuming the classification in Section 2. Check chordality, solve
the exact cover, and test possible marks in dimension five.
"""
from collections import Counter
from itertools import combinations, product

V = range(16)
BITS = (1, 2, 4, 8)
short = frozenset((x, y) for x, y in combinations(V, 2)
                  if (x ^ y).bit_count() == 3)
diagonals = frozenset((x, 15 ^ x) for x in range(8))
edges = short | diagonals
facets = [frozenset(e for e in short if (e[0] ^ e[1]) == (15 ^ k)
                    and (e[0] & k) == b) for k in BITS for b in (0, k)]
if not (len(edges) == 40 and all(len(f) == 4 for f in facets)):
    raise AssertionError("Failed check at original line 19")


def center(v, color, active):
    """Simplicial in the complement on the active vertices."""
    near = set()
    for a, b in color:
        if v == a:
            near.add(b)
        if v == b:
            near.add(a)
    nonneighbors = active - near - {v}
    return not any(a in nonneighbors and b in nonneighbors for a, b in color)


def cochordal(color):
    active = set(V)
    while active:
        vertex = next((v for v in active if center(v, color, active)), None)
        if vertex is None:
            return False
        active.remove(vertex)
    return True


def color_candidates():
    for pair in edges:
        choices = []
        for facet in facets:
            forced = [e for e in facet if set(pair).intersection(e)]
            if not (len(forced) <= 1):
                raise AssertionError("Failed check at original line 49")
            choices.append(forced or facet)
        for hits in product(*choices):
            for ds in combinations(diagonals, 2):
                color = frozenset(hits + ds)
                if pair in color and all(center(x, color, set(V)) for x in pair):
                    if cochordal(color):
                        yield color


colors = sorted(set(color_candidates()), key=sorted)
by_edge = {e: [c for c in colors if e in c] for e in edges}


def covers(free):
    if not free:
        yield ()
        return
    for c in by_edge[min(free)]:
        if c <= free:
            for rest in covers(free - c):
                yield (c,) + rest


def markset(cover):
    sets = []
    for c in cover:
        marks = {x for x in V if all(e in c for e in short if x in e)}
        if not (len(marks) == 2 and all(center(x, c, set(V)) for x in marks)):
            raise AssertionError("Failed check at original line 77")
        sets.append(marks)
    marked = frozenset().union(*sets)
    if not (len(marked) == 8):
        raise AssertionError("Failed check at original line 80")
    return marked


def layer_kind(marked):
    if len({x.bit_count() % 2 for x in marked}) == 1:
        return 0
    targets = [k for k in BITS if len({x & k for x in marked}) == 1]
    if not (len(targets) == 1):
        raise AssertionError("Failed check at original line 88")
    return targets[0]


layer_counts = Counter()
for cover in covers(edges):
    marked = markset(cover)
    k = layer_kind(marked)
    for x in set(V) - marked:
        for c in cover:
            hits = [e for e in short & c if x in e]
            if not (len(hits) <= 2):
                raise AssertionError("Failed check at original line 99")
            if len(hits) == 2:
                if not (k and any((a ^ b) == 15 ^ k for a, b in hits)):
                    raise AssertionError("Failed check at original line 101")
    layer_counts[marked] += 1
print(f"4-cube colors: {len(colors)}")
print(f"Unordered covers: {sum(layer_counts.values())}")
print(f"Mark sets: {len(layer_counts)}")
print(f"Parity covers: {sum(v for s,v in layer_counts.items() if not layer_kind(s))}")
print(f"Coordinate covers: {sum(v for s,v in layer_counts.items() if layer_kind(s))}")
if not ((len(colors), sum(layer_counts.values()), len(layer_counts)) == (160, 240, 10)):
    raise AssertionError("Failed check at original line 108")

# Translate the full vertex to zero. Each layer through it now has five
# mark sets, represented by 0 for parity or the bit of the fixed coordinate.
B = (1, 2, 4, 8, 16)
profiles = list(product(*[(0,) + tuple(k for k in B if k != i) for i in B]))
if not (len(profiles) == 3125):
    raise AssertionError("Failed check at original line 114")


def compatible(profile, x):
    """Apply (*) only to layers through zero whose membership is known."""
    keep = set()
    missed = []
    for i, k in zip(B, profile):
        if x & i:
            continue
        marked = (x & k) == 0 if k else x.bit_count() % 2 == 0
        if marked:
            keep.add(i)
        else:
            missed.append(k)
    for k in missed:
        if len(keep) > 2 or (len(keep) == 2 and k not in keep):
            return False
    return True


for weight in (1, 2):
    profiles = [p for p in profiles if all(compatible(p, x) for x in range(32)
                                           if x.bit_count() == weight)]
    print(f"Through-zero profiles after weight {weight}: {len(profiles)}")
if not (profiles == [(0, 0, 0, 0, 0)]):
    raise AssertionError("Failed check at original line 139")

# Weight-two points have three known marks, hence must be fully marked.
# Determine the opposite layer choices directly from the local mark sets.
for i in B:
    def project(x):
        return (x & (i-1)) | ((x >> 1) & ~(i-1))
    needed = {project(i ^ j) for j in B if i != j}
    options = [s for s in layer_counts if needed <= s]
    if not (len(options) == 1):
        raise AssertionError("Failed check at original line 148")
    if not (options[0] == frozenset(project(x) for x in range(32)
                                   if x & i and x.bit_count() % 2 == 0)):
        raise AssertionError("Failed check at original line 149")

# Layer antipodes of 0 share its color and are now marked everywhere.
# Every pair of them shares another layer and violates the mark distance.
partners = [31 ^ i for i in B]
for x, y in combinations(partners, 2):
    if not (x.bit_count() == y.bit_count() == 4):
        raise AssertionError("Failed check at original line 156")
    if not (x & y and (x ^ y).bit_count() == 2 < 3):
        raise AssertionError("Failed check at original line 157")
print("All opposite layers forced to global even parity.")
print("Contradiction: same-color marks in a common layer at distance 2.")
