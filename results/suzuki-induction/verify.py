# Python 3, standard library only. Polynomials over the Gaussian integers.
# A key is (sorted real variable names, power of i reduced to 0 or 1).


def require(condition):
    if not condition:
        raise AssertionError('exact check failed')


class P(dict):
    def __add__(p, q):
        out = P(p)
        for k, c in q.items():
            out[k] = out.get(k, 0) + c
            if not out[k]:
                del out[k]
        return out

    def __neg__(p):
        return P({k: -c for k, c in p.items()})

    def __sub__(p, q):
        return p + (-q)

    def __mul__(p, q):
        out = P()
        for (u, i), a in p.items():
            for (v, j), b in q.items():
                k = (tuple(sorted(u + v)), (i+j) % 2)
                out[k] = out.get(k, 0) + (-1 if i == j == 1 else 1)*a*b
        return P({k:c for k,c in out.items() if c})

    def bar(p):
        return P({(u,i): (-a if i else a) for (u,i),a in p.items()})

def var(name):
    return P({((name,), 0): 1})

O, I, J = P(), P({((),0):1}), P({((),1):1})
d,t,a,b,c,x,y = map(var, 'dtabcxy')
z = x + J*y
def matrix(f):
    return [[f(i,j) for j in range(3)] for i in range(3)]

def E(r,s):
    return matrix(lambda i,j: I if (i+1,j+1) == (r,s) else O)

def add(*xs):
    return matrix(lambda i,j: sum((v[i][j] for v in xs), O))

def scale(p,X):
    return matrix(lambda i,j: p*X[i][j])

def mul(X,Y):
    return matrix(lambda i,j: sum((X[i][k]*Y[k][j] for k in range(3)), O))

def dot(X,Y):
    return sum((u.bar()*v for r,s in zip(X,Y) for u,v in zip(r,s)), O)

def norm2(X):
    return dot(X,X)

D = [[d,O,O],[O,I,O],[O,O,I]]
X, Y = E(2,3), add(E(3,1),E(1,2))
def T(X,Y):
    return add(mul(mul(X,D),Y), scale(-I,mul(mul(Y,D),X)))

def gram(X,Y):
    return norm2(X)*norm2(Y) - dot(X,Y)*dot(Y,X)

require(T(X,Y) == add(E(2,1),scale(-I,E(1,3))))
require(norm2(T(X,Y)) == gram(X,Y) == I+I)
require(dot(X,Y) == O)
def generic(prefix):
    return matrix(lambda i,j: var(f'{prefix}{i}{j}r')+J*var(f'{prefix}{i}{j}i'))

U,V = generic('u'),generic('v')
m = dot(T(X,Y),add(T(U,Y),T(X,V)))
g = dot(X,U)*norm2(Y)+dot(Y,V)*norm2(X)
require(m+m.bar() == g+g.bar())
A = [[a,O,O],[O,b,z],[O,z.bar(),c]]
def line(X):
    return add(X,scale(t,add(mul(A,X),mul(X,A))))

L,M = line(X),line(Y)
h = x*x+y*y
require(gram(L,M)-norm2(T(L,M)) == t*t*t*t*h*((a-b)*(a-b)+(a-c)*(a-c)+h+h))
for W,r in [(E(1,1), d*d),(E(3,2), O)]:
    Q = add(X,scale(t,W))
    require(gram(Q,Y) == (I+I)*(I+t*t))
    require(norm2(T(Q,Y)) == (I+I)*(I+r*t*t))
for S in [add(X,Y),add(X,scale(-I,Y))]:
    require(mul(S,list(zip(*S))) == matrix(lambda i,j: I if i==j else O))
print('PASS: base, 36 real derivatives, full quartic, ascent/descent, orthogonal pair')

# Check the scalar expansion in the final proposition independently of dimension.
def normsq(c):
    return c*c.bar()

def coeff2(poly):
    return P({(tuple(v for v in u if v != 't'),j):k
              for (u,j),k in poly.items() if u.count('t') == 2})

def overlap(s):
    return var(s+'x') + J*var(s+'y')

hp,hq,hl,hs = map(var, ['hp','hq','hl','hs'])
P0,Q0,L0,S0 = [I+t*h+t*t*var('k'+s)
                for h,s in zip([hp,hq,hl,hs],'pqls')]
w,v = overlap('w'),overlap('v')
W,V = t*w+t*t*overlap('W'),t*v+t*t*overlap('V')
cross = W*V.bar() + W.bar()*V
nb = P0*L0+S0*Q0+cross
nu = P0*normsq(V)+S0*Q0*Q0+Q0*cross
nv = L0*P0*P0+Q0*normsq(W)+P0*cross
delta2 = (I+I)*(nu+nv)-(P0+Q0)*nb
require(delta2 == ((Q0-P0)*(S0*Q0-L0*P0)
                  +(I+I)*(P0*normsq(V)+Q0*normsq(W))+(P0+Q0)*cross))
require(coeff2(delta2) == (hq-hp)*(hs+hq-hl-hp)+(I+I)*normsq(w+v))
print('PASS: general block expansion and second-order coefficient')

# Use twice the indicated generator to avoid half-integer coefficients.
X = add(E(2,3),scale(-I,E(3,2)))
Y = add(E(1,2),E(2,1))
A = scale(J,X)
L,M = line(X),line(Y)
N,G = norm2(T(L,M)),gram(L,M)
u = t+t
u2 = u*u
D0 = I+I+I+I
require(G == D0 + (D0+I)*u2 + u2*u2)
require((I+I)*N == G + (D0+D0)*u2)
A = [[a,O,O],[O,b,x],[O,x,c]]
L,M = line(X),line(Y)
require((I+I)*norm2(T(L,M)) == gram(L,M))
print('PASS: real and complex directions at value one half')
