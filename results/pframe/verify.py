"""Exact polynomial identities and geometry for the 600-cell. Python 3.9+."""
from collections import Counter
from itertools import permutations, product


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def Q(z):
    return z*(z-4)*(z-1)**2*(z*z-3*z+1)**2


def polynomial_checks():
    for z in range(11):
        W = [1,z-1]
        for _ in range(8):
            W.append((z-2)*W[-1]-W[-2])
        B = z*(z-1)*(z*z-3*z+1)
        require(B == W[0]+3*W[1]+4*W[2]+3*W[3]+W[4], ("B", z))
        require((z-4)*B == W[5]+W[4]-W[3]-2*W[2]-W[1], ("mode 5", z))
        c5 = (8386,17353,13319,5250,905,3,0,3,0,1)
        c6 = (1484,3123,2491,1058,214,6,0,3,1)
        ct = (0,-7,-15,-14,-6,-2,0,5,7,4)
        def ev(c):
            return sum(u*v for u,v in zip(W,c))
        require(ev(c5)==7*z**5*(z*z-12*z+56)+(z-5)*Q(z), ("7R5", z))
        require(ev(c6)==4*z**5*(12-z)+Q(z), ("4R6", z))
        require(ev(ct)==(4*z-13)*Q(z), ("degree reduction", z))
        scaled = (0,28*4*z**4,28*(29*z**4+4*z**3*(z-1)),
                  28*(71*z**4+33*z**3*(z-1)+4*z*z),
                  28*(56*z**4+104*z**3*(z-1)+29*z*z+4*z*(z-1)),
                  4*ev(c5),7*ev(c6),28*z**5)
        # Bidegree at most (10,8) after multiplication by z+w.
        for w in range(1,10):
            lhs = (z+w)*sum(r*w**j for j,r in enumerate(scaled))
            rhs = 28*(z**5*Q(-w)+w**5*Q(z)) + w**5*(7*w+4*z-20)*Q(z)*(z+w)
            require(lhs == rhs, ("minorant",z,w))


# Work in Z[phi]. A pair denotes u + v*phi, where phi^2=1+phi.
def multiply(x,y):
    u,v = x
    a,b = y
    return (u*a+v*b,v*a+u*b+v*b)


def add(x,y):
    return (x[0]+y[0],x[1]+y[1])


def negate(x):
    return (-x[0],-x[1])


def dot(x,y):
    value = (0,0)
    for a,b in zip(x,y):
        value = add(value,multiply(a,b))
    return value


def vertices():
    # Doubled coordinates avoid rational denominators.
    signs = (-1,1)
    for i in range(4):
        for sign in signs:
            yield tuple((2*sign if j==i else 0,0) for j in range(4))
    for s in product(signs,repeat=4):
        yield tuple((a,0) for a in s)
    for p in permutations(range(4)):
        if sum(i>j for k,i in enumerate(p) for j in p[k+1:]) % 2:
            continue
        for u,v,w in product(signs,repeat=3):
            t = ((0,0),(u,0),(0,v),(-w,w))
            yield tuple(t[k] for k in p)


def geometry_checks():
    X = set(vertices())
    require(len(X)==120, "vertex count")
    graph = {}
    profile = Counter({(0,0):30,(2,-1):24,(1,0):40,(1,1):24,(4,0):2})
    for x in X:
        require(tuple(map(negate,x)) in X, "antipode")
        require(dot(x,x)==(4,0), "unit vector")
        graph[x] = set()
        counts = Counter()
        moments = [(0,0)]*10
        for y in X:
            e = dot(x,y)
            if e==(0,2):
                graph[x].add(y)
            u,v = multiply(e,e)
            require(u%4 == v%4 == 0, "dot square")
            z = (u//4,v//4)
            counts[z] += 1
            W = [(1,0),add(z,(-1,0))]
            for _ in range(8):
                W.append(add(multiply(add(z,(-2,0)),W[-1]),negate(W[-2])))
            moments = [add(a,b) for a,b in zip(moments,W)]
        require(counts==profile, ("profile",x))
        require(moments==[(120 if k in (0,6) else 0,0) for k in range(10)], ("moments",x))
        require(len(graph[x])==12, "degree")
    for x,neighbours in graph.items():
        for y in neighbours:
            require(len(neighbours & graph[y])==5, "edge link")
            partner = tuple(add(multiply((0,1),p),negate(q)) for p,q in zip(x,y))
            require(partner in neighbours, "tangent antipode")
    seen = {next(iter(X))}
    todo = list(seen)
    while todo:
        new = graph[todo.pop()]-seen
        todo.extend(new)
        seen.update(new)
    require(seen==X, "connectivity")


if __name__=="__main__":
    polynomial_checks()
    geometry_checks()
    print("Exact polynomial identities passed on a determining 11 by 9 grid.")
    print("120 vertices, 60 lines, 10 moments per vertex and all 720 edge links passed.")
