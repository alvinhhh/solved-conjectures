"""Exact examples for distinct cycle lengths, leaf attachments and collisions."""

from collections import Counter, defaultdict
from itertools import permutations, product


def check(condition, *context):
    if not condition:
        raise RuntimeError(context)


def cycle(n):
    return {(i, (i+1) % n) for i in range(n)}


def multiply(a, b):
    out = Counter()
    for (c,f,e), u in a.items():
        for (d,g,k), v in b.items():
            out[c+d, f+g, e+k] += u*v
    return out


def assignments(vertices, adj):
    def use(left, images):
        if not left:
            yield images
            return
        v = left[0]
        for w in sorted(adj[v] | {v}):
            if w not in images:
                yield from use(left[1:], images+(w,))
    yield from use(vertices, ())


def restricted_histogram(n, edges, order, deleted=frozenset()):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    vertices = tuple(v for v in order if v not in deleted)
    for row in adj:
        row.difference_update(deleted)
    rank = {v:i for i,v in enumerate(vertices)}
    result = Counter()
    for images in assignments(vertices, adj):
        p = dict(zip(vertices, images))
        left = set(vertices)
        count = 0
        while left:
            i = min(left)
            count += 1
            while i in left:
                left.remove(i)
                i = p[i]
        result[count, sum(i == j for i,j in p.items()),
               sum(rank[i] < rank[j] for i,j in p.items())] += 1
    return result


def decorated(n, edges, order, leaves):
    """Sum over root sets of transpositions with new leaves."""
    answer = Counter()
    for choices in product((0,1), repeat=len(leaves)):
        selected = {v for v,take in enumerate(choices) if take}
        copies = 1
        for v in selected:
            copies *= leaves[v]
        if not copies:
            continue
        m = sum(leaves)
        for (c,f,e), a in restricted_histogram(n, edges, order, selected).items():
            answer[c+m, f+m-len(selected), e+len(selected)] += copies*a
    return answer


def attachment_controls():
    for n, graph, leaves in (
        (4, cycle(4), (1,0,0,0)),
        (5, {(i,j) for i in (0,1) for j in (2,3,4)}, (0,0,0,1,2)),
        (4, {(i,j) for i in range(4) for j in range(i)}, (0,1,2,3)),
    ):
        k = n
        augmented = graph.copy()
        for v, d in enumerate(leaves):
            for _ in range(d):
                augmented.add((v, k))
                k += 1
        counts = set()
        for suffix in permutations(range(1,n)):
            order = (0,) + suffix
            hist = decorated(n, graph, order, leaves)
            literal = restricted_histogram(k, augmented, order+tuple(range(n,k)))
            check(hist == literal, "leaf expansion", n, order)
            counts.add(frozenset(hist.items()))
        goal = 2 if len(graph)==4 else (4 if n==5 else 1)
        check(len(counts)==goal, "separation", n, leaves, len(counts))
        print("core size and leaf counts, distinct polynomials:", n, leaves, len(counts))

    # The two square orders have absolute circulations 2 and 0.
    orders = ((0,1,2,3),(0,1,3,2))
    for leaf_count in (0,1):
        masses = [decorated(4,cycle(4),o,(leaf_count,)) for o in orders]
        other = [restricted_histogram(4,cycle(4),o) for o in orders]
        types = {frozenset(multiply(a,b).items()) for a in masses for b in other}
        check(len(types) == 3 + leaf_count, "disjoint squares")
        print("two disjoint squares, added leaves, distinct polynomials:", leaf_count, len(types))


def parallel_paths(lengths):
    """Directly enumerate feasible path sums, without the length test."""
    def path_polynomial(k):
        prev, curr = Counter({(0,0,0):1}), Counter({(1,1,0):1})
        for _ in range(k):
            prev,curr = curr, (multiply(curr,{(1,1,0):1})
                               + multiply(prev,{(1,0,1):1}))
        return prev
    pairs = []
    for i,a in enumerate(lengths):
        for j,b in enumerate(lengths[:i]):
            tail = Counter({(0,0,0):1})
            for k, d in enumerate(lengths):
                if k not in (i,j):
                    tail = multiply(tail, path_polynomial(d-1))
            pairs.append((i,j,a+b,tail))
    classes = defaultdict(set)
    for s in product(*(range(-d,d+1,2) for d in lengths)):
        if any(abs(s[i]-s[j]) == m for i,j,m,_ in pairs):
            continue
        profile = tuple(abs(s[i]-s[j]) for i,j,_,_ in pairs)
        counts = Counter()
        for d,(_,_,m,tail) in zip(profile,pairs):
            for k in ((m+d)//2, (m-d)//2):
                counts.update(multiply(tail, {(1,0,k):1}))
        classes[frozenset(counts.items())].add(profile)
    sep = all(len(v)==1 for v in classes.values())
    check(sep == (len(set(lengths))==len(lengths) or lengths==(1,2,2)), lengths)
    print("lengths, profiles, distinct polynomials:", lengths,
          sum(map(len,classes.values())), len(classes))


def large_witness():
    # Two disjoint cycles of the same length. Swapping their circulations
    # keeps the polynomial and changes the absolute profile.
    length = 705604
    u = (705602,312456,312456,705602)
    d = len(u)
    b = 4*(d+1)
    radius = 4*b**d
    check(max(map(abs,u)) > radius)
    initial = u
    steps = 0
    while max(map(abs,u)) > radius:
        m = max(map(abs,u))
        # Choose a large step first. The pigeonhole bound guarantees
        # some admissible k in the range.
        for k in range(b**d,0,-1):
            v = tuple((2*k*i+m)//(2*m) for i in u)
            if all(b*abs(k*i-m*j)<m for i,j in zip(u,v)):
                break
        else:
            raise ArithmeticError("no step")
        w = tuple(i-2*j for i,j in zip(u,v))
        check(max(map(abs,w)) < m, w)
        for a in product((-1,0,1), repeat=d):
            x = sum(i*j for i,j in zip(a,u))
            y = sum(i*j for i,j in zip(a,w))
            check(abs(y)<=abs(x) and (x==y==0 or x*y>0), a, x,y)
        u = w
        steps += 1
    check(all(i%2 == length%2 and abs(i) <= length-2 for i in initial+u))
    check(u[0]!=u[1] and u==(u[3],u[2],u[1],u[0]))
    print("compression, radius, steps, before and after:", radius, steps, initial, u)


if __name__=="__main__":
    attachment_controls()
    for lengths in [(1,2,2),(2,2,2),(1,2,3,4),(1,2,2,4),(1,2,3,4,5),(2,3,4,5,6)]:
        parallel_paths(lengths)
    large_witness()
