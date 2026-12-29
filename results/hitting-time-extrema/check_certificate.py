"""Exact finite checks of the subdivision and lazy-walk identities."""
from fractions import Fraction as Q
from itertools import combinations, product


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def graph(n, edges):
    g = [set() for _ in range(n)]
    for x, y in edges:
        check(0 <= x < n and 0 <= y < n and x != y and y not in g[x])
        g[x].add(y)
        g[y].add(x)
    return g


def connected(g):
    seen = {0}
    stack = [0]
    while stack:
        for y in g[stack.pop()]:
            if y not in seen:
                stack.append(y)
                seen.add(y)
    return len(seen) == len(g)


def column(g, t):
    """Solve the first-step equations by rational elimination with target t pinned."""
    n = len(g)
    a = [[Q(i == j) if i == t else Q(len(g[i]) if i == j else -(j in g[i]))
          for j in range(n)] + [Q(0 if i == t else len(g[i]))] for i in range(n)]
    for k in range(n):
        pivot = a[k][k]
        check(pivot)
        a[k] = [x / pivot for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                a[i] = [x - a[i][k]*y for x, y in zip(a[i], a[k])]
    return [r[-1] for r in a]


def first_step(g, t, z):
    return z[t] == 0 and all(
        len(g[x]) * z[x] == len(g[x]) + sum(z[y] for y in g[x])
        for x in range(len(g)) if x != t)


def subdivision(f):
    n = len(f)
    arcs = [(x,y) for x, row in enumerate(f) for y in sorted(row)]
    ports = {e: i+n for i,e in enumerate(arcs)}
    g = graph(n+len(arcs),
              [(x,ports[x,y]) for x,y in arcs] +
              [(ports[x,y],ports[y,x]) for x,y in arcs if x < y])
    m = sum(map(len,g))//2
    check(2*m == 3*len(arcs) and connected(g))
    J = list(zip(*(column(f, y) for y in range(n))))
    A = max(map(max,J))
    B = min(J[x][y]+J[y][x] for x,y in arcs)
    errors = set()
    for t in range(len(g)):
        if t < n:
            z = [9*row[t] for row in J]
        else:
            u,v = arcs[t-n]
            z = [6*row[u]+3*row[v]+Q(4*m,3)-2-2*(J[u][v]+J[v][u]) for row in J]
        z.extend((2*z[x]+z[y])/3+2-Q(4*m,3)*(ports[x,y]==t)
                  -Q(2*m,3)*(ports[y,x]==t) for x,y in arcs)
        check(first_step(g,t,z), n,t)
        check(max(z) <= max(9*A+2,9*A+Q(4*m,3)-2*B))
        if t == n:
            for i in (0,t,ports[v,u]):
                z[i] += 1
                check(not first_step(g,t,z))
                z[i] -= 1
                errors.add(i)
    check(len(errors) == 3)
    return len(g)**2, J


def lazy_rows(f):
    n = len(f)
    check(all(len(row)==7 for row in f))
    r = [[Q(i==j) for j in range(n)] for i in range(n)]
    v = [[Q(0)]*n for _ in range(n)]
    for k in range(10):
        yield r, v
        v = [[x+y for x,y in zip(a,b)] for a,b in zip(v,r)]
        r = [[a[i]/2 + sum(a[j] for j in f[i])/14 for i in range(n)] for a in r]


def green(f,J):
    n = len(f)
    m = max(map(max,J))
    cases = 0
    for r,v in lazy_rows(f):
        for x,y in product(range(n), repeat=2):
            d = [a-b for a,b in zip(r[x],r[y])]
            check(min(r[x]) >= 0 and sum(r[x]) == 1)
            residual = sum(w*J[i][y] for i,w in enumerate(d))
            check(J[x][y] == Q(n,2)*(v[y][y]-v[x][y]) + residual)
            check(abs(residual) <= sum(map(abs,d))*m/2)
            cases += 1
    return cases


def worked_example():
    """All entries use integer numerators with common denominator 14**k."""
    q, k = 113, 32
    n = 2*q
    shifts = [x for x in range(q) if pow(x,7,q)==1]
    check(len(shifts)==7)
    f = graph(n, [(x,q+(x+s)%q) for x in range(q) for s in shifts])
    check(connected(f) and all(len(row)==7 for row in f))
    # Translations and (side,x) -> (1-side,-x) act transitively.
    # Check directly that the n maps taking 0 to each target are automorphisms.
    for t in range(n):
        p = [(i//q ^ (t//q))*q + (t+(-1 if t>=q else 1)*(i%q))%q
             for i in range(n)]
        check(p[0]==t and len(set(p))==n)
        check(all({p[z] for z in row}==f[p[i]] for i,row in enumerate(f)))
    r = [1] + [0]*(n-1)
    v = [0]*n
    D = 1
    for _ in range(k):
        v = [14*(x+y) for x,y in zip(v,r)]
        r = [7*r[i]+sum(r[j] for j in row) for i,row in enumerate(f)]
        D *= 14
    check(sum(r)==D and sum(v)==k*D)
    # By symmetry it suffices to check the column with target zero.
    # Two rows are separated by at most twice the distance to uniform.
    dist = 2*sum(abs(x*n-D) for x in r)
    high = v[0]-min(v)
    low = v[0]-max(v[i] for i in f[0])
    check(100*dist <= n*D)
    check(100*high <= 241*D)
    check(100*low >= 199*D)
    print("Mix7 on 226 vertices, k=32, epsilon=1/100")
    print("terminal upper",Q(dist,n*D))
    print("potential upper",Q(high,D))
    print("edge lower",Q(low,D))


def main():
    graphs = pairs = green_pairs = 0
    for n in range(2,5):
        edges = list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            f = graph(n,[e for i,e in enumerate(edges) if mask>>i&1])
            if connected(f):
                pairs += subdivision(f)[0]
                graphs += 1
    for n in (8,10):
        f = graph(n, [(x,y) for x,y in combinations(range(n),2)
                      if n==8 or (y-x) not in (1,n-1)])
        total,J = subdivision(f)
        pairs += total
        graphs += 1
        green_pairs += green(f,J)
    print("kernels",graphs,"subdivision ordered pairs",pairs,"green identities",green_pairs)
    worked_example()


if __name__=="__main__":
    main()
