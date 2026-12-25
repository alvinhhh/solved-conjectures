"""Check, straight from the definition, that data/witness45.json dominates F_4(K_{2,9}). Standard library only."""
import json
import os
import sys
from itertools import combinations

here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, "..", "data", "witness45.json")
V = [str(i) for i in range(9)] + ["a", "b"]
edges = {frozenset((x, str(i))) for x in "ab" for i in range(9)}
verts = [frozenset(s) for s in combinations(V, 4)]
raw = json.load(open(path))
D = {frozenset(s) for s in raw}
if not (len(raw) == len(D) == 45 and D <= set(verts)):
    sys.exit("FAIL: witness is not a set of 45 distinct 4-subsets")
# adjacency: the symmetric difference is an edge of K_{2,9}
bad = [v for v in verts if v not in D and not any((v ^ d) in edges for d in D)]
kinds = [sum(1 for d in D if len(d & {"a", "b"}) == k) for k in (0, 1, 2)]
print(f"vertices {len(verts)}; witness size {len(D)}; members with 0,1,2 of a,b: {kinds}; undominated {len(bad)}")
if len(verts) != 330 or bad:
    sys.exit("FAIL")
print("PASS")
