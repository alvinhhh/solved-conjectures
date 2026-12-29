"""Check the tree and cycle blocks, including all changes of one or two labels."""
from collections import Counter
from itertools import combinations
from fractions import Fraction

def require(ok, witness):
    if not ok:
        raise ValueError(witness)

def skeleton(D, cycle):
    graph = []
    def add(parent=None):
        v = len(graph)
        graph.append([])
        if parent is not None:
            graph[parent].append(v)
            graph[v].append(parent)
        return v

    if cycle:
        for j in range(D-1):
            add(None if not j else j-1)
        graph[0].append(D-2)
        graph[-1].append(0)
        for j in range(D-1):
            add(j)
    else:
        level = [add()]
        if D % 2:
            level.append(add(0))
        for _ in range(D//2):
            level = [add(v) for v in level for _ in range(3-len(graph[v]))]
    return graph

def build(k, cycle):
    tree = skeleton(k-4, cycle)
    ends = [v for v, a in enumerate(tree) if len(a) == 1]
    parents = sorted({tree[v][0] for v in ends})
    middle = parents + [v for v in range(len(tree)) if v not in ends and v not in parents]
    p, t = len(parents), len(middle)
    require(2*p >= t and p > 0, (k,p,t))
    g, kind, row = [], [], []

    def add(label, i=-1):
        v = len(g)
        g.append(set())
        kind.append(label)
        row.append(i)
        return v

    def join(u,v):
        require(u != v and v not in g[u], (u,v))
        g[u].add(v)
        g[v].add(u)

    hubs = [add("H") for _ in middle]
    toward = {}
    supports = []
    for i in range(5):
        a = [add("L" if j in ends else "C", i) for j in range(len(tree))]
        for j, neighbors in enumerate(tree):
            for r in neighbors:
                if j < r:
                    join(a[j], a[r])
        for j, v in enumerate(middle):
            h = hubs[(j + (i%2)*p) % t]
            toward[a[v]] = h
            join(a[v],h)
        sub = []
        for v in ends:
            for _ in range(3):
                z = add("Z",i)
                toward[z] = a[v]
                join(z,a[v])
                sub.append(z)
        supports.append(sub)
    for i in range(5):
        for x,y in zip(supports[i], supports[(i+1)%5]):
            b = add("B")
            join(x,b)
            join(y,b)

    count = Counter(kind)
    require(all(len(g[v]) == dict(B=2,Z=3,C=4,L=4,H=5)[c] for v,c in enumerate(kind)), count)
    require(all(len({row[v] for v in g[h]}) == 5 for h in hubs), hubs)
    reach = {0}
    todo = [0]
    while todo:
        new = g[todo.pop()] - reach
        todo.extend(new)
        reach.update(new)
    require(len(reach) == len(g), "connectivity")
    return g, kind, row, toward, t

def verify(k, cycle):
    g, kind, row, toward, t = build(k, cycle)
    degree = list(map(len, g))
    q = k-1
    n, e = len(g), sum(degree)//2
    require((n,e) == ((41*t,60*t) if cycle else (41*t+70,60*t+95)), (k,n,e))
    # Exhaust the unchanged graph. Store pairs of useful prefixes found
    # at each leaf and at each terminal parent of a tree traversal.
    prefixes = [[] for _ in g]
    def extend(v, path):
        require(len(path) < k, path)
        if ((kind[v] == "L" and len(path) == q) or
                (kind[v] == "C" and len(path) == q-1)):
            prefixes[v].append(path)
        for w in g[v]:
            if degree[w] >= degree[v] and w not in path:
                extend(w, path + (w,))
    for u in range(n):
        extend(u,(u,))
    for u, a in enumerate(g):
        if kind[u] == "L":
            require(prefixes[u], u)
        if kind[u] == "H":
            require(sum(bool(prefixes[c]) for c in a) >= 2, u)

    def prefix(y, avoid):
        return next(path for path in prefixes[y] if avoid not in path)

    def witness(x,y):
        # B = low, C = internal, Z = support, L = leaf, H = hub.
        if y is not None and "BCZLH".index(kind[x]) > "BCZLH".index(kind[y]):
            x,y = y,x
        last = () if y is None else (y,)
        if kind[x] == "B":
            z,w = g[x]
            if y is not None and kind[y] in "CL" and row[w] == row[y]:
                z,w = w,z
            return (z,x,w) + prefix(toward[w], None)[:1:-1]
        if kind[x] == "C":
            h = toward[x]
            for c in g[h]:
                if row[c] == row[x] or not prefixes[c]:
                    continue
                if y is not None and kind[y] == "C" and row[c] == row[y]:
                    continue
                return prefix(c,y) + (h,x)
            require(y is not None and kind[y] == "C", (x,y))
            return prefix(x,y) + (y,toward[y])
        if kind[x] == "Z":
            return prefix(toward[x],y) + (x,)
        if kind[x] == "L":
            return prefix(x,y) + last
        c = next(c for c in g[x] if prefixes[c])
        return prefix(c,y) + (x,) + last

    def test(x,y=None):
        # The witness is generated on the old adjacency lists.
        path = witness(x,y)
        if y is not None:
            g[x].add(y)
            g[y].add(x)
        require(len(path) == k or (y is None and len(path) == q and path[-1] == x), (x,y,path))
        require(len(set(path)) == len(path), (x,y,path))
        labels = [len(g[v]) + int(y is None and v == x) for v in path]
        require(all(v in g[u] for u,v in zip(path,path[1:])), (x,y,path))
        require(all(r <= s for r,s in zip(labels,labels[1:])), (x,y,path,labels))
        if y is not None:
            g[x].remove(y)
            g[y].remove(x)
    for u in range(n):
        test(u)
    cases = Counter()
    for u,v in combinations(range(n),2):
        if v not in g[u]:
            test(u,v)
            cases[tuple(sorted((kind[u],kind[v])))] += 1
    m = sum(cases.values())
    require(m == n*(n-1)//2-e and len(cases) == 15 and degree == list(map(len,g)), (k,m))
    print("cycle" if cycle else "tree", k, "n",n,"e",e,"density",Fraction(e,n),
          "raises",n,"insertions",m,flush=True)

if __name__ == "__main__":
    for order in (9,10):
        for ring in (False,True):
            verify(order,ring)
