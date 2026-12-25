"""Independent small checks of the finite criterion and the constructive path."""
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, product
from random import Random

def require(ok, *info):
    if not ok:
        raise AssertionError(info)

def graphs(n):
    edges = list(combinations(range(n), 2))
    for g in range(1 << len(edges)):
        a = [0] * n
        for i, (u, v) in enumerate(edges):
            if g >> i & 1:
                a[u] |= 1 << v
                a[v] |= 1 << u
        yield tuple(a)

def cycle(n):
    return tuple((1 << ((i-1)%n)) | (1 << ((i+1)%n)) for i in range(n))

def members(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v -= b

def profile(x, n):
    return tuple(sum((y>>i) & 1 for y in x) for i in range(n))

def small_quotient(a, w, k):
    allowed = [tuple(sum(1<<i for i in s) for s in combinations(range(k), t)) for t in w]
    def construct(masks):
        u = len(masks)
        if u == len(a):
            yield tuple(sum(((c>>r)&1)<<v for v,c in enumerate(masks)) for r in range(k))
            return
        for c in allowed[u]:
            if all(not (c & masks[v]) for v in members(a[u] & ((1<<u)-1))):
                yield from construct(masks+[c])
    return list(construct([]))

def transfers(a, x):
    for i, mask in enumerate(x):
        for v in members(mask):
            b = 1<<v
            for j, dest in enumerate(x):
                if not dest & (b | a[v]):
                    y = list(x)
                    y[i] ^= b
                    y[j] |= b
                    yield tuple(y), (i, j, v)

def reach(x, neighbors, target=None):
    parent = {x: None}
    q = deque([x])
    while q:
        s = q.popleft()
        if s == target:
            break
        for t, move in neighbors(s):
            if t not in parent:
                parent[t] = s, move
                q.append(t)
    return parent

def labelled(a, w, k):
    base = tuple(v for v,d in enumerate(w) for _ in range(d))
    nei = [tuple(j for j,u in enumerate(base) if i!=j and (u==v or a[v]>>u&1))
           for i,v in enumerate(base)]
    def build(x):
        i = len(x)
        if i == len(base):
            yield x
            return
        for c in range(k):
            if all(j>=i or x[j]!=c for j in nei[i]):
                yield from build(x+(c,))
    def moves(x):
        for i,b in enumerate(x):
            for c in range(k):
                if b!=c and all(x[j]!=c for j in nei[i]):
                    yield x[:i]+(c,)+x[i+1:], (b,c,base[i])
    def project(x):
        cols = [0]*k
        for c, v in zip(x,base):
            cols[c] |= 1<<v
        return tuple(cols)
    return list(build(())), moves, project, base

def blocks(x, y, n, spare):
    todo = {i for i in range(len(x)) if x[i]!=y[i]}
    if spare in todo:
        first = spare
    else:
        first = None
    while todo:
        i = first if first is not None else min(todo)
        first = None
        for l in range(1,len(todo)+1):
            found = False
            for extra in combinations(sorted(todo-{i}),l-1):
                block = (i,)+extra
                if profile([x[j] for j in block],n)==profile([y[j] for j in block],n):
                    found = True
                    break
            if found:
                break
        require(found)
        todo.difference_update(block)
        yield block

def patch(a, w, k, x, y, moves, project, base, totals):
    n=len(a)
    X,Y=project(x),project(y)
    spare=Y.index(0)
    for block in blocks(X,Y,n,spare):
        ids=list(block)
        if not any(Y[i]==0 for i in block):
            require(X[spare]==0 and spare not in block)
            ids.append(spare)
            totals['extra_spares']+=1
        covered=0
        for i in ids:
            covered |= X[i]
        for v in range(n):
            if not covered>>v&1:
                other=next(i for i,c in enumerate(X) if c>>v&1)
                require(other not in ids)
                ids.append(other)
                covered |= X[other]
                totals['extra_covers']+=1
        start=tuple(X[i] for i in ids)
        goal=tuple(Y[i] if i in block else X[i] for i in ids)
        require(min(profile(start,n)) and 0 in goal)
        require(profile(start,n)==profile(goal,n))
        parent=reach(start,lambda z:transfers(a,z),goal)
        require(goal in parent,a,w,k,block,start,goal)
        path=[]
        here=goal
        while here!=start:
            here, mv=parent[here]
            path.append(mv)
        for i,j,v in reversed(path):
            legal=[z for z,m in moves(x) if m==(ids[i],ids[j],v)]
            require(len(legal)==1)
            x=legal[0]
            totals['transfers']+=1
        X=tuple(Y[i] if i in block else X[i] for i in range(k))
        require(project(x)==X)
        totals['blocks']+=1
    require(project(x)==Y)
    for i,v in enumerate(base):
        if x[i]==y[i]:
            continue
        j=next(j for j,u in enumerate(base) if v==u and x[j]==y[i])
        old=x[i]
        for ix, c in [(i,spare),(j,old),(i,y[i])]:
            new=x[:ix]+(c,)+x[ix+1:]
            require(any(new==z for z,_ in moves(x)))
            x=new
        totals['swaps']+=1
    require(x==y)
    totals['paths']+=1

def maximal_sets(a):
    def maximal(x):
        return all(bool(x >> v & 1) == (not (adj & x))
                   for v, adj in enumerate(a))
    return [x for x in range(1 << len(a)) if maximal(x)]

def replace_one(row, maximal):
    for i, old in enumerate(row):
        for new in maximal:
            if old != new:
                yield tuple(sorted(row[:i] + (new,) + row[i+1:])), (old, new)

def check_exit(family, shorter, maximal, n, totals):
    minimum = tuple(map(min, zip(*(profile(p,n) for p in family | {shorter}))))
    require(family and min(minimum) > 0)
    for new in maximal:
        require(tuple(sorted(shorter+(new,))) not in family)
    for p in family:
        counts = profile(p,n)
        for q,(old,new) in replace_one(p, maximal):
            if q not in family:
                require(any(counts[v] == minimum[v] for v in members(old & ~new)))
                totals['exits'] += 1

def check_covers(a,w,k,totals):
    maximal = maximal_sets(a)
    def sufficient(p):
        return all(d>=b for d,b in zip(profile(p,len(a)), w))
    shorter = next(p for p in combinations_with_replacement(maximal,k-1) if sufficient(p))
    universe = {p for p in combinations_with_replacement(maximal,k) if sufficient(p)}
    extensions = {tuple(sorted(shorter+(j,))) for j in maximal}
    require(extensions <= universe)
    def neighbors(p):
        for q,mv in replace_one(p,maximal):
            if q in universe:
                yield q,mv
    possible = set(reach(min(extensions),neighbors))
    require(extensions <= possible)
    totals['sufficient_multisets'] += len(universe)
    if possible == universe:
        return True
    check_exit(universe-possible,shorter,maximal,len(a),totals)
    return False

def run():
    totals=Counter()
    rng=Random(125)
    def test(a,w,k,expect=True,frozen=None):
        states=small_quotient(a,w,k)
        if not any(0 in x for x in states):
            return
        colors,moves,project,base=labelled(a,w,k)
        projected={project(x):x for x in colors}
        require(set(states)==set(projected))
        for z in states:
            require({(project(t),m) for t,m in moves(projected[z])}==set(transfers(a,z)))
        first=next(z for z in states if 0 in z)
        tgt=projected[first]
        p=reach(first,lambda z:transfers(a,z))
        full=reach(tgt,moves)
        require((len(p)==len(states))==(len(full)==len(colors))==expect)
        require(check_covers(a,w,k,totals)==expect)
        totals['groups']+=1
        totals['labelled']+=len(colors)
        totals['lists']+=len(states)
        if not expect:
            require(any(not list(transfers(a,z)) for z in states) == frozen)
            totals['negative_control']+=1
            return
        for x in rng.sample(colors,min(5,len(colors))):
            patch(a,w,k,x,tgt,moves,project,base,totals)
    for n in range(1,5):
        for a in graphs(n):
            totals['base_graphs']+=1
            for k in range(2,5):
                for w in product(range(1,k),repeat=n):
                    if sum(w)<=5:
                        test(a,w,k)
    test(cycle(6),(1,)*6,3,False,True)
    a = cycle(6)+(1<<7,1<<6)
    test(a,(1,)*8,3,False,False)
    opposite = (9,18,36)
    family = {tuple(sorted(b|s for b,s in zip(opposite,ends)))
              for ends in product((64,128),repeat=3) if len(set(ends))==2}
    require(len(family)==6)
    shorter = (21|64,42|128)
    m = maximal_sets(a)
    require(all(x in m for p in family | {shorter} for x in p))
    check_exit(family,shorter,m,8,totals)
    test(cycle(7),(1,)*7,4)
    test(cycle(5),(1,)*5,4)
    for name in ('extra_spares','extra_covers','swaps','transfers','blocks','negative_control'):
        require(totals[name]>0,name)
    print('PASS',dict(sorted(totals.items())))

if __name__=='__main__':
    run()
