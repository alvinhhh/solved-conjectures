"""Finite certificate for the partial-swap entropy gap, using only integers and Fractions."""
from fractions import Fraction as F

R = range(3)
M = [8, 16, 24]
D = [-2, 2, 0]
J = [[0, 2, 1], [-2, 0, 2], [-1, -2, 0]]
# A and B are (diag(M) +/- (diag(D) + iJ)) / 48.
if not (sum(M) == 48 and sum(D) == 0):
    raise ArithmeticError("trace normalization")
for i in R:
    if not (M[i] - abs(D[i]) > sum(map(abs, J[i]))):
        raise ArithmeticError("strict diagonal dominance")
    for j in R:
        if not (J[i][j] == -J[j][i]):
            raise ArithmeticError("skew-symmetry")
        # K = -i[D_actual,M_actual], strictly off-diagonal entries 1/144.
        if not (J[i][j]*(M[j]-M[i])*144 == (i != j)*48**2):
            raise ArithmeticError("commutator coefficient")

# Check both marginal formulas directly, with Gaussian integer arithmetic.
def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c

def add(*pairs):
    return tuple(map(sum,zip(*pairs)))

def direct_marginals(q):
    def entry(i,j,sign):
        return ((M[i]+sign*D[i])*int(i==j),sign*J[i][j])

    def tensor(i,j,k,l):
        return mul(entry(i,k,1),entry(j,l,-1))

    # U=((q+1)I+i|q-1|Swap)/sqrt(2(q^2+1)).
    p,w=q+1,abs(q-1)
    def joint(i,j,k,l):
        return add(mul((p*p,0),tensor(i,j,k,l)),
                   mul((w*w,0),tensor(j,i,l,k)),
                   mul((0,p*w),tensor(j,i,k,l)),
                   mul((0,-p*w),tensor(i,j,l,k)))

    for i in R:
        for j in R:
            yield i,j,1,add(*(joint(i,k,j,k) for k in R))
            yield i,j,-1,add(*(joint(k,i,k,j) for k in R))

N = 80
r = F(3, 5)
def entropy_minus_log_three(q, sign):
    # u=2t-1, v=sqrt(1-u^2), both rational. q=0 denotes the midpoint.
    h = q*q+1
    a, b = 2*q, abs(q*q-1)
    if not (a*a+b*b == h*h):
        raise ArithmeticError("circle identity")
    L = 144*h
    # Integer matrix C=L(3X-I), where X is the output marginal.
    x = [9*(M[i]*h + sign*a*D[i])-L for i in R]
    z = [[(3*sign*b*int(i!=j), 9*sign*a*J[i][j]) for j in R] for i in R]
    if not (sum(x)==0):
        raise ArithmeticError("centered trace")
    for i,j,side,(re,im) in direct_marginals(q):
        if sign!=side:
            continue
        # The direct calculation gives entries scaled by 48^2 * 2h.
        diag=int(i==j)
        scale=48**2*2*h
        if not (L*(3*re-diag*scale)==scale*(x[i]*diag+z[i][j][0])):
            raise ArithmeticError("real part of a marginal")
        if not (L*3*im==scale*z[i][j][1]):
            raise ArithmeticError("imaginary part of a marginal")
    for i in R:
        if not (abs(x[i])+sum(abs(v)+abs(w) for v,w in z[i]) <= r*L):
            raise ArithmeticError("spectral bound")
    # tr(C^2) and det(C) for a traceless Hermitian 3x3 matrix.
    s = [z[i][(i+1)%3] for i in R]
    w = [v*v+y*y for v,y in s]
    p2 = sum(v*v for v in x)+2*sum(w)
    (a1,a2),(b1,b2),(c1,c2)=s
    cycle = (a1*b1-a2*b2)*c1-(a1*b2+a2*b1)*c2
    det = x[0]*x[1]*x[2]-sum(w[i]*x[(i+2)%3] for i in R)+2*cycle
    if not (p2%2==0):
        raise ArithmeticError("parity of the second trace moment")
    p = [3, 0, p2]
    for n in range(3,N+1):
        p.append((p2//2)*p[n-2]+det*p[n-3])
    return -sum(F((-1)**n*p[n],3*n*(n-1)*L**n) for n in range(2,N+1))

q = 2**21
t = F((q+1)**2,2*(q*q+1))
gap = sum(entropy_minus_log_three(q,sign)-entropy_minus_log_three(0,sign) for sign in [1,-1])
err = 4*r**(N+1)/(N*(N+1)*(1-r))
print('t =',t)
print('outward rounded bounds in 10^-18 nats:',(gap-err)*10**18//1,-((err-gap)*10**18//1))
if not (gap-err>0):
    raise ArithmeticError("strict improvement")
if not (F(334296,10**18)<gap-err and gap+err<F(334297,10**18)):
    raise ArithmeticError("entropy enclosure")
