"""Count raw scores by coalition types, using only the definitions. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from time import monotonic
import signal


def count_scores(q, w, sizes):
    """Count each labelled coalition once by binomial multiplicities.

    A type of voter can be substituted only when present, and only by an
    absent voter. Determine strict dominance by finding an actual witness,
    so unequal weights by themselves never mark a forbidden shift.
    """
    types = list(product(*(range(s+1) for s in sizes)))
    weight = {a:sum(x*y for x,y in zip(a,w)) for a in types}
    ids = range(len(sizes))
    strict = {(i,j) for i in ids for j in ids if w[i] > w[j] and
              any(a[i] and a[j]<sizes[j] and weight[a]>=q>weight[a]-w[i]+w[j]
                  for a in types)}
    assert strict == {(i,j) for i in ids for j in ids if i<j}
    swings = [0] * len(sizes)
    shift = [0] * len(sizes)
    shift_types = []
    for a in types:
        if weight[a] < q:
            continue
        multiplicity = prod(comb(s,c) for s,c in zip(sizes,a))
        members = [i for i in ids if a[i]]
        critical = [i for i in members if weight[a]-w[i] < q]
        for i in critical:
            swings[i] += a[i]*multiplicity
        if len(critical) != len(members):
            continue
        if any(a[i] and a[j]<sizes[j] and weight[a]-w[i]+w[j]>=q
               for i,j in strict):
            continue
        shift_types.append(a)
        for i in members:
            shift[i] += a[i]*multiplicity
    for z in (swings,shift):
        for i in ids:
            assert z[i] % sizes[i] == 0
            z[i] //= sizes[i]
    costs = {}
    for i,j in sorted(strict):
        delta, rev = swings[i]-swings[j], shift[j]-shift[i]
        assert delta > 0
        costs[i,j] = Q(rev,rev+delta) if rev > 0 else Q(0)
    return swings, shift, shift_types, costs, len(types)


def make_game(k,l,x,y):
    return (k*x+l*y+1, (l*y+1,l*y,x,y), (1,1,k,l))


def direct(game, verbose=False):
    q, w, sizes = game
    k,l = sizes[2:]
    x,y = w[2:]
    assert sum(a*b for a,b in zip(sizes,w)) >= 2*q
    b,s,t,c,total = count_scores(q,w,sizes)
    assert b[0]-b[1] == 2
    assert max(c.values()) == c[0,1]
    expected = {(1,1,0,0),(1,0,k,0)}
    expected.update((0,1,k-a,(a*x)//y+1) for a in range(k+1))
    assert set(t) == expected
    value = sum(comb(k,a)*comb(l,(a*x)//y+1) for a in range(k+1))
    assert s[:2] == [2,value+1]
    assert c[0,1] == Q(value-1,value+1)
    if verbose:
        print("Quota, weights, multiplicities:", game)
        print("Coalition types:", total, "Shift-minimal types:", len(t))
        print("Banzhaf:", b)
        print("Shift:", s)
        print("Exact game cost:", max(c.values()))
    return c[0,1]


def main():
    signal.alarm(25)
    start = monotonic()
    original = (650, (326,325,27,13), (1,1,12,25))
    challenger = (765, (391,390,34,15), (1,1,11,26))
    old = direct(original, True)
    new = direct(challenger, True)
    assert old == Q(12619936875, 12619936877)
    assert new == Q(12653826951, 12653826953)
    assert new > old
    print("Improvement:", new-old)
    for k in range(2,10):
        for m in range(3):
            direct(make_game(k, 2*k+1+m, 2*k+3, k+1))
            d = 3 if m < 2 else 5
            y = d*k+1
            direct(make_game(k, 2*k+4+m, 2*y+d*d, y))
    print(f"All checks passed, including 48 further games, in {monotonic()-start:.2f}s")
    signal.alarm(0)


if __name__ == "__main__":
    main()
