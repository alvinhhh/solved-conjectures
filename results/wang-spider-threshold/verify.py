"""Python 3.10+, standard library only. Run without -O to enable assertions."""
from math import prod
from collections import Counter
from itertools import product


def canonical(tree):
    """Least parenthesized rooted tree over all choices of root."""
    def rooted(v,parent):
        return '('+''.join(sorted(rooted(u,v) for u in tree[v] if u!=parent))+')'
    return min(rooted(i,None) for i in range(len(tree)))


def tree_levels(limit):
    # Every tree is obtained from a smaller one by attaching a leaf.
    level = {'()': ((),)}
    for i in range(1,limit):
        nxt = {}
        for tree in level.values():
            for j in range(i):
                child = tree[:j]+(tree[j]+(i,),)+tree[j+1:]+((j,),)
                nxt[canonical(child)] = child
        level = nxt
        yield i+1,level.values()



def group(arms):
    v = prod(arms)
    return v + sum(v // d for d in arms)


def balanced(p, total):
    q, r = divmod(total, p)
    assert q > 0
    return (q,) * (p - r) + (q + 1,) * r


def count_direct(tree):
    """Test every subset for connectedness, then apply single legal forces."""
    n = len(tree)
    adj = [sum(1 << j for j in tree[i]) for i in range(n)]
    full = (1 << n) - 1
    count = 0
    for s in range(1, full+1):
        seen = fringe = s & -s
        while fringe:
            v = fringe & -fringe
            fringe ^= v
            fresh = adj[v.bit_length()-1] & s & ~seen
            fringe |= fresh
            seen |= fresh
        if seen != s:
            continue
        blue = s
        while blue != full:
            remaining = blue
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                out = adj[bit.bit_length()-1] & ~blue
                if out and not (out & (out - 1)):
                    blue |= out
                    break
            else:
                break
        count += (blue == full)
    return count


def check_trees():
    counts = Counter()
    for n,trees in tree_levels(10):
        for tree in trees:
            arms = {i: [] for i, deg in enumerate(map(len,tree)) if deg >= 3}
            if not arms:
                continue
            for u,deg in enumerate(map(len,tree)):
                if deg != 1:
                    continue
                prev, v, d = u, next(iter(tree[u])), 1
                while len(tree[v]) == 2:
                    prev, v = v, next(w for w in tree[v] if w != prev)
                    d += 1
                arms[v].append(d)
            assert count_direct(tree) == prod(map(group,arms.values()))
            counts[n] += 1
    print('Direct subset checks of every nonpath tree, by order', dict(counts),flush=True)


def check_merge():
    trials = 0
    for a in range(1,5):
        for b in range(1,5):
            for lengths in product(range(1,5),repeat=a+b):
                d,*rest = lengths
                left,right = rest[:a-1],rest[a-1:]
                P,Q = prod(left),prod(right)
                before = group([d]+left)*group(right)
                after = group([d+1]+rest)
                delta = P*Q - (group(left)-P)*(d*(group(right)-Q)-Q)
                assert after-before == delta
                if min(lengths)==d and d>=(a-1)*(b-1):
                    assert delta>=0
                    assert (delta==0) == (d==(a-1)*(b-1) and max(lengths)==d)
                trials+=1
    print('Exact two-group comparisons',trials,flush=True)


def table(pmax,limit):
    # DP over arbitrary ordered groups with arbitrary positive total arm length.
    # Rows are (leaf count, number of groups of size >=2 capped at 2).
    # Empty stem vertices can only hurt. A permutation puts two eligible
    # groups at the path ends. Only within-group balancing is used here.
    best = [[[0]*(limit+1) for _ in range(3)] for _ in range(pmax+1)]
    best[0][0][0] = 1
    options = {a:[(m+1,group(balanced(a,m))) for m in range(a,limit)]
               for a in range(1,pmax+1)}
    for p in range(pmax):
        for k,row in enumerate(best[p]):
            for n,val in enumerate(row):
                if not val: continue
                for a in range(1,pmax-p+1):
                    target = best[p+a][min(2,k+(a>=2))]
                    for cost,gain in options[a]:
                        m = n+cost
                        if m>limit: break
                        if val*gain>target[m]: target[m] = val*gain
    return best


def check_threshold():
    maximum = 12
    tie = lambda p: p*((p-2)**2//4)+2
    dp = table(maximum, tie(maximum)+2*maximum)
    for p in range(5,maximum+1):
        end = tie(p)+2*p
        def gap(n): return group(balanced(p,n-1))-dp[p][2][n]
        assert all(dp[p][2][n]>0 for n in range(p+2,end+1))
        last = max(n for n in range(p+2,end+1) if gap(n)<=0)
        assert last==tie(p) and gap(last)==0
        print(f'p={p}  tested n={p+2}..{end}  last nonpositive gap at {last}'
              f'  gap there and next two orders: {gap(last)}, {gap(last+1)}, {gap(last+2)}',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification.")
    check_trees()
    check_merge()
    check_threshold()
