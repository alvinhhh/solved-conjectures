"""Exact finite lemma for a two-column, three-row neighborhood grid."""
from itertools import permutations, combinations
from collections import Counter

def test():
    points = range(6)
    pairs = []
    for a in combinations(points,3):
        b = tuple(i for i in points if i not in a)
        if all(i<j for i,j in zip(a,b)):
            pairs.append((a,b))
    assert len(pairs)==5
    counts = Counter()
    for p in permutations(points):
        ordered = lambda part: sorted(part,key=p.__getitem__)
        count = sum(all(i<j for i,j in zip(ordered(a),ordered(b))) for a,b in pairs)
        counts[count]+=1
        near = all(abs(p[i]-i)<=1 for i in points)
        far = all(abs(p[i]-(5-i))<=1 for i in points)
        assert (count==5)==(near or far),p
    assert sum(counts.values())==720 and counts[5]==26
    print("Number of permutations per stable-state count",dict(sorted(counts.items())))
if __name__=='__main__':
    test()
