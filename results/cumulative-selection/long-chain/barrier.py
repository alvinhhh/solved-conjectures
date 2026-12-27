"""Integer proof of a uniform obstruction for the geometric extensions."""
from fractions import Fraction
from check import H, SEED, scale

B = 10**12
N, D = 1663991890, 1000000000
DELTA = 430576214500
# s is stored in units of 1/(B*N). Weights are in units of 1/B.
def rowsn(n):
    r = Fraction(281,200)
    return list(SEED[:14])+[scale(SEED[14],r**k) for k in range(n)]+[
        scale(t,r**n) for t in SEED[14:]]

def step(state, j, w, q, u, paired):
    s, hist = state
    if not (s>0):
        raise AssertionError('barrier.py failed at check 16')
    a = q*B - (DELTA if paired and j==4 else 0) + (B if paired and j==5 else 0)
    lo, hi = q-1, w-1
    if j==5:
        if paired:
            hi = min(hi,12)
        else:
            lo = max(lo,13)
    if not (0<=lo<=hi):
        raise AssertionError('barrier.py failed at check 24')
    def loss(c):
        return N*sum(b*(H(x-q)-H(min(x,c)-q)) for x,b in hist if x>c)
    if s>loss(lo)+B*N*(H(w-q+1)-H(lo-q+1)):
        if not (j>5 and lo==q-1):
            raise AssertionError('barrier.py failed at check 28')
        return None
    # On each interval the coefficient is a convex quadratic in c.
    pieces = []
    left = lo
    for right in sorted({x for x,b in hist if lo<x<hi}|{hi}):
        h = sum(b for x,b in hist if x>=right)
        pieces.append((left,right,h))
        left = right
    def valid(t):
        for left,right,h in pieces:
            # Evaluate at an integer minimizer using the first difference.
            v = (a+t*(q-1))*B*N+(B+t)*N*h*q
            k = (N-D)*B*B+t*B*N+(B+t)*N*h
            c = min(right,max(left,v//k))
            value = (B+t)*(s-loss(c)) - B*B*(N-D)*(H(w)-H(c)) \
                    + B*N*a*(w-c)-t*B*N*(H(w-q+1)-H(c-q+1))
            if value<0:
                return False
        return True
    low, high = 0,12*B
    if not (valid(low)):
        raise AssertionError((j, w, q, s))
    while low<high:
        mid = (low+high+1)//2
        if valid(mid):
            low = mid
        else:
            high = mid-1
    t = low
    if not (valid(t)):
        raise AssertionError('barrier.py failed at check 57')
    if paired and j==5:
        if not ((B+t)*DELTA<=B*B):
            raise AssertionError('barrier.py failed at check 59')
    s = (B+t)*s//B+B*(N-D)*(H(u)-H(w))-N*a*(u-w)
    hist = [(x,((B+t)*b+B-1)//B) for x,b in hist if x>q]
    hist.append((w,t))
    return s,hist

def verify(n,paired):
    state = (B*(N-D),[])
    rows = rowsn(n)
    for j,((w,q,_),(u,_,_)) in enumerate(zip(rows,rows[1:]),1):
        state = step(state,j,w,q,u,paired)
        if state is None:
            return j
    if not (state[0] > 0):
        raise AssertionError((n, paired, state[0]))
    return len(rows)

if __name__=='__main__':
    for paired in (True,False):
        k = verify(60,paired)
        print('Paired',paired,'obstruction at',k)
        if not (k==(61 if paired else 12)):
            raise AssertionError('barrier.py failed at check 79')
        ends = [verify(n,paired) for n in range(max(k-15,0))]
        if not (all(stop<24+n for n,stop in enumerate(ends))):
            raise AssertionError('barrier.py failed at check 81')
        print('Shorter ends',ends)
