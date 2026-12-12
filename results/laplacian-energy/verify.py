"""Build an N2b counterexample and check it with exact integer arithmetic."""
from itertools import combinations
from pathlib import Path

def construct(s, t, q):
    assert s >= 4 and t >= 1 and 1 <= q <= s*(s-3)//4
    h = s*(s-2)
    sizes = [s*s,h,h,h]*t
    edges,starts = set(),[]
    n = 0
    for size in sizes:
        starts.append(n)
        for i,j in combinations(range(size),2):
            if size == h or (i//s != j//s and i%s != j%s):
                edges.add((n+i,n+j))
        n += size
    for u,v in zip(starts,starts[1:]+starts[:1]):
        for j in range(q):
            edges.add((min(u,v)+j,max(u,v)+j))
    return n,sorted(edges)

def adjacency(n,edges):
    a = [set() for _ in range(n)]
    for u,v in edges:
        assert 0 <= u < v < n and v not in a[u]
        a[u].add(v)
        a[v].add(u)
    reached = {0}
    while True:
        new = set().union(*(a[u] for u in reached))-reached
        if not new:
            break
        reached |= new
    assert len(reached) == n
    return a

def independence(a, remaining):
    if not remaining:
        return 0
    v = max(remaining, key=lambda i:len(a[i] & remaining))
    other = remaining-{v}
    return max(1+independence(a,other-a[v]), independence(a,other))

def inertia_by_traces(a):
    # Characteristic polynomial of L-dI via Newton identities.
    n = len(a)
    total = sum(map(len,a))
    assert total % n == 0
    d = total//n
    power = [[int(i==j) for j in range(n)] for i in range(n)]
    traces = [n]
    coeff = [1]
    for k in range(1,n+1):
        nxt = []
        for i,neighbors in enumerate(a):
            row = [(len(neighbors)-d)*v for v in power[i]]
            for j in neighbors:
                row = [x-y for x,y in zip(row,power[j])]
            nxt.append(row)
        power = nxt
        traces.append(sum(power[i][i] for i in range(n)))
        num = -sum(coeff[k-i]*traces[i] for i in range(1,k+1))
        assert num % k == 0
        coeff.append(num//k)
    # Real-rooted by symmetry. Descartes applied at x and -x is exact.
    def changes(c):
        seq = [x for x in c if x]
        return sum(x*y<0 for x,y in zip(seq,seq[1:]))
    pos = changes(coeff)
    neg = changes([x*(-1)**i for i,x in enumerate(coeff)])
    null = next(i for i,x in enumerate(reversed(coeff)) if x)
    assert pos+neg+null == n
    return d,neg,null,pos,coeff

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run this checker without optimization so that all assertions execute.')
    n,edges = construct(4,1,1)
    path = Path(__file__).with_name('witness40.edges')
    assert path.read_text() == ''.join(f'{u} {v}\n' for u,v in edges)
    a = adjacency(n,edges)
    alpha = independence(a,set(range(n)))
    d,neg,null,pos,coeff = inertia_by_traces(a)
    assert (n,len(edges),alpha,d,neg,null,pos) == (40,160,7,8,4,27,9)
    assert 2*d*neg < 2*(n-alpha)
    print(f'n={n}, edges={len(edges)}, connected, alpha={alpha}, mean degree={d}')
    print(f'L-dI inertia: negative={neg}, zero={null}, positive={pos}')
    print(f'LE <= {2*d*neg} < {2*(n-alpha)} = 2(n-alpha)')
    print('det(xI-(L-dI)), descending coefficients:',coeff)
    print('sample parameters checked for connectivity and counts, s t q n m LE/2-bound tau:')
    for s,t,q in [(4,2,1),(5,1,2),(8,2,10),(12,1,27)]:
        n,e = construct(s,t,q)
        a = adjacency(n,e)
        h = s*(s-2)
        assert 2*len(e) <= n*h
        assert 4*t*h < n-t*(s+3)
        print(s,t,q,n,len(e),4*t*h,n-t*(s+3))
