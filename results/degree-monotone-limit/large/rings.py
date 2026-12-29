"""Check the two and three tree rings, including all changes of one or two labels."""
from collections import Counter
from itertools import combinations
from fractions import Fraction

def require(ok, witness):
    if not ok:
        raise ValueError(witness)

def skeleton(D):
    graph = []
    def add(parent=None):
        v = len(graph)
        graph.append([])
        if parent is not None:
            graph[parent].append(v)
            graph[v].append(parent)
        return v

    level = [add()]
    if D % 2:
        level.append(add(0))
    for _ in range(D//2):
        level = [add(v) for v in level for _ in range(3-len(graph[v]))]
    return graph

def build(k, copies):
    tree = skeleton(k-4)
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

    m = t//5
    require(m%2 == 0 and 5*m == t and copies >= 2, (t,m,copies))
    hubs = [[add("H") for _ in range(m)] for _ in range(copies)]
    toward = {}
    supports = []
    odd = (k-4)%2
    branch = {}
    def walk(v,prev,tag):
        branch[v] = tag
        for w in tree[v]:
            if w != prev:
                walk(w,v,tag)
    if odd:
        walk(0,1,0)
        walk(1,0,1)
    else:
        for v in tree[0]:
            walk(v,0,v)
    for i in range(copies):
        a = [add("L" if j in ends else "C", i) for j in range(len(tree))]
        for j,neighbors in enumerate(tree):
            for v in neighbors:
                if j < v:
                    join(a[j],a[v])
        incident = hubs[i] + hubs[i-1]
        left = list(parents)
        assigned = {}
        spare = []
        for j,h in enumerate(incident):
            r = next(v for v in left if not odd or branch[v] == j%2)
            left.remove(r)
            assigned[r] = h
            spare += [(h,branch[r])] * (2 if j < m else 1)
        if not odd:
            assigned[0] = spare.pop(0)[0]
        match = {}
        def place(v,seen):
            for p,(_,tag) in enumerate(spare):
                if p in seen or branch[v] == tag:
                    continue
                seen.add(p)
                if p not in match or place(match[p],seen):
                    match[p] = v
                    return True
            return False
        for v in middle:
            if v not in parents and v not in assigned:
                require(place(v,set()),v)
        for p,(h,_) in enumerate(spare):
            v = match[p] if p in match else left.pop()
            assigned[v] = h
        require(not left and set(assigned)==set(middle), assigned)
        for j,h in assigned.items():
            toward[a[j]] = h
            join(a[j],h)
        sub = []
        for v in ends:
            for _ in range(3):
                z = add("Z",i)
                toward[z] = a[v]
                join(z,a[v])
                sub.append(z)
        supports.append(sub)
    for i in range(copies):
        for x,y in zip(supports[i], supports[(i+1)%copies]):
            b = add("B")
            join(x,b)
            join(y,b)

    count = Counter(kind)
    require(all(len(g[v]) == dict(B=2,Z=3,C=4,L=4,H=5)[c] for v,c in enumerate(kind)), count)
    require(all(len({row[v] for v in g[h]}) == 2 for block in hubs for h in block),hubs)
    reach = {0}
    todo = [0]
    while todo:
        new = g[todo.pop()] - reach
        todo.extend(new)
        reach.update(new)
    require(len(reach) == len(g), "connectivity")
    return g, kind, row, toward, t

def verify(k, copies):
    g, kind, row, toward, t = build(k, copies)
    degree = list(map(len, g))
    q = k-1
    n, e = len(g), sum(degree)//2
    require((5*n,5*e)==(copies*(41*t+70), copies*(60*t+95)), (n,e,k))
    shorter = [[] for _ in g]
    # Exhaust the unchanged graph. Store pairs of useful prefixes found
    # at each leaf and at each terminal parent of a tree traversal.
    prefixes = [[] for _ in g]
    def extend(v, path):
        require(len(path) < k, path)
        if ((kind[v] == "L" and len(path) == q) or
                (kind[v] == "C" and len(path) == q-1)):
            prefixes[v].append(path)
        if kind[v]=="C" and len(path)==k-4+(k%2):
            shorter[v].append(path)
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
            # Try a full prefix, a changed parent, then the short central route.
            for v,w in [(x,y)] + ([(y,x)] if y is not None and kind[y]=="C" else []):
                h = toward[v]
                for p in g[h]:
                    for path in prefixes[p]:
                        if v not in path and w not in path:
                            return path+(h,v)
                if w is not None and kind[w]=="C":
                    for path in prefixes[v]:
                        if w not in path:
                            return path+(w,toward[w])
            require(y is not None and kind[y]=="C",(x,y))
            for p in g[toward[x]]:
                for path in shorter[p]:
                    if x not in path and y not in path:
                        return path+(toward[x],x,y)+(() if k%2 else (toward[y],))
            raise ArithmeticError((x,y))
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
    print("k", k, "trees",copies,"n",n,"e",e,"density",Fraction(e,n),
          "raises",n,"insertions",m,flush=True)


if __name__ == "__main__":
    for order in (10,13):
        for copies in (2,3):
            verify(order,copies)
