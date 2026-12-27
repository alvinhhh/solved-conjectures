"""Standalone exact audit of the finite claims of PROOF.md. Run python3 -B independent.py."""
from fractions import Fraction as R
from math import comb, factorial, prod
from collections import Counter
from hashlib import sha256
from itertools import pairwise



def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


a, b, c, h = R(1,4), R(1,3), R(2,5), R(1,2)
edges = list(map(R, '1/4 13/50 11/40 3/10 1/3 3/8 39/100 2/5 21/50 9/20 1/2'.split()))
caps = list(map(R, '13/50 11/40 3/10 8/25 317/1000 338/1000 352/1000 9/25 337/1000 303/1000'.split()))
omissions = [set('U1 L3'.split())]*4 + [set('U3 L5'.split())]*3 + [set('L2 U5 U3'.split())]*3
cap = R(9,25)

def proposal(p):
    require(0 < p <= h)
    if p <= a or p in (b,h): return ('U1',)
    if p < b: return ('U1','L3')
    if p < c: return ('U3','L5')
    if p == c: return ('U3',)
    return ('L2','U5')

def grid(points):
    """All points themselves, and one sample per open interval."""
    points = sorted(set(points))
    return points + [(x+y)/2 for x,y in pairwise(points)]

def band(i):
    if i < 20:
        return list(zip(edges, edges[1:], caps, omissions))
    return [(a,h,cap,set())]

def check_caps():
    require(len(edges)==11 and edges[0]==a and edges[-1]==h)
    require(len(caps)==len(omissions)==10)
    for lo,hi,C,_ in band(1):
        require(lo < hi and C <= cap)
        if hi <= b:
            # Use the increasing branch up to 8/25, then the decreasing branch.
            cut = R(8,25)
            if lo <= cut: require(min(cut,hi) <= C)
            if hi >= cut: require((1-max(cut,lo))**3 <= C)
        elif hi <= c:
            require(b <= lo and hi**2*(3-2*hi) <= C)
        else:
            require(c <= lo and (1-lo)**2 <= C)
        if lo <= c <= hi: require(c**2*(3-2*c) <= C)
    # Sigma^2 >= 65*3/32 for the large-set estimate, conditional on the cited theorem.
    require(a*(1-a)==R(3,16))
    gap=R(65*3,32)*(h-cap)**2-R('0.3440')**2
    require(gap>0)
    print('caps and squared normal comparison OK, gap',gap)

def chambers(i):
    """For each side use the closed or open interval with the same set of allowed hits.
    Work with the number of boundary hits actually included, not CDF indices."""
    bands=band(i)
    points=grid(edges+[R(r,i) for r in range(i+1) if a<=R(r,i)<=h])
    keys=set()
    for p in points:
        rows = [idx for idx,(l,u,_,_) in enumerate(bands) if l<=p<=u]
        require(rows)
        if p == c and i < 20: require(rows==[6,7])
        for side in ('U','L'):
            label=side+str(i)
            possible=[r for r in range(i+1) if (r>=p*i if side=='U' else r<=p*i)]
            r=min(possible) if side=='U' else max(possible)
            live=[row for row in rows if label not in bands[row][3]]
            if a<p<h and p!=b:
                allowed=set(proposal(p))
                if p>c: allowed.add('U3')
                require((not live)==(label in allowed), (i,p,label,rows,live))
            for row in live:
                l,u,C,_=bands[row]
                # The endpoint is open exactly when hit count r changes there.
                if side=='U':
                    q=max(l,R(r-1,i))
                    offset=int((r-1)==i*q)
                    require(p>=q and (not offset or p>q))
                    j=r-1
                else:
                    q=min(u,R(r+1,i))
                    offset=-int((r+1)==i*q)
                    require(p<=q and (not offset or p<q))
                    j=r
                require(l<=q<=u and 0<=j<i)
                # Affine domain bounds for every n >= N.
                N=max(60,2*i)
                require(j<=N*q+R(offset,q.denominator)<=N*h)
                keys.add((row,side,j,q,offset,C))
    # Check against the displayed inclusive j ranges, independently of grid generation.
    for row,(lo,hi,_,omit) in enumerate(bands):
        for side in 'UL':
            J=[j for w,s,j,*_ in keys if (w,s)==(row,side)]
            if side+str(i) in omit: require(not J)
            else:
                from math import floor,ceil
                pos=(lambda t: ceil(i*t)-1) if side=='U' else (lambda t: floor(i*t))
                require(sorted(J)==list(range(pos(lo),pos(hi)+1)))
    return sorted(keys)

def times(v,slope,base):
    """Multiply a Newton series in z by base+slope*z, with no differencing."""
    w=[0]*(len(v)+1)
    for s,x in enumerate(v):
        w[s]+=(base+s*slope)*x
        w[s+1]=(s+1)*slope*x
    return w

def build(i,N,side,j,q,off,C):
    # Both sides as sums from zero. For U count misses, including all <= i-j-1.
    d=q.denominator
    slope=q.numerator
    if side=='U':
        slope=d-slope
        off=-off
        j=i-j-1
    x0=slope*N+off
    y0=d*N-x0
    # Factor out the common first i-j failure factors. Horner in the success factors.
    num=[comb(i,j)]
    fail=[1]
    for t in range(j-1,-1,-1):
        fail=times(fail,d-slope,y0-(i-t-1)*d)
        num=times(num,slope,x0-t*d)
        m=comb(i,t)
        num=[x+m*y for x,y in zip(num,fail,strict=True)]
    for t in range(i-j):
        num=times(num,d-slope,y0-t*d)
    # (N+z)_i = i! sum_s binom(N,i-s) binom(z,s).
    scale=d**i*factorial(i)*C.numerator
    return [C.denominator*x-scale*comb(N,i-s) for s,x in enumerate(num)]

def moments(i,n,side,j,q,off,C,weights):
    # Expand indicator{hits>j} in binomial moments using binomial inversion.
    # E binom(X,r) = binom(i,r)*(x)_r/(n)_r. Use integer scaling throughout.
    d=q.denominator
    u=q.numerator*n+off
    high=0
    total=1
    for r in range(i,0,-1):
        high=(high+weights[r]*total)*(u-(r-1)*d)
        total*=d*(n-r+1)
    return C.denominator*(high if side=='U' else total-high)-C.numerator*total

def polynomials():
    counts=Counter()
    digest=sha256()
    smallest=None
    for i in range(1,65):
        N=max(60,2*i)
        # i+1 distinct arguments determine a degree <= i polynomial. Include an extrapolation.
        samples=[(z,[comb(z,s) for s in range(i+1)]) for z in [*range(0,2*i+1,2),1001]]
        for row,side,j,q,off,C in chambers(i):
            v=build(i,N,side,j,q,off,C)
            require(len(v)==i+1 and min(v)>0, (i,row,side,j,v))
            weights=[0]*(j+1)+[(-1)**(r-j-1)*comb(r-1,j)*comb(i,r) for r in range(j+1,i+1)]
            for z,vals in samples:
                expected=moments(i,N+z,side,j,q,off,C,weights)
                require(sum(x*y for x,y in zip(v,vals,strict=True))==expected,(i,row,side,j,z))
            margin=R(v[0],C.denominator*q.denominator**i*comb(N,i)*factorial(i))
            record=(margin,i,row+1,side,j,q,off)
            if smallest is None or record<smallest: smallest=record
            counts['tests']+=1
            counts['coefficients']+=len(v)
            counts['evaluations']+=len(samples)
            counts['unit corrections']+=int(bool(off))
            counts['short' if i<20 else 'long']+=1
            digest.update((str((i,row,side,j,str(q),off,str(C),v))+'\n').encode())
    require((counts['tests'],counts['coefficients'])==(1482,53710))
    print(dict(counts))
    print('smallest P(N) normalized (margin,i,row,side,j,q,off)',smallest)
    print('independent coefficient stream SHA256',digest.hexdigest())

def ff(x,t):
    return prod(range(x-t+1,x+1))

def formula(n,k,choice):
    f=n-k
    u={'U1':k,'L2':ff(f,2),'L3':ff(f,3),'U3':ff(k,3)+3*ff(k,2)*f,
       'L5':ff(f,5)+5*k*ff(f,4),'U5':ff(k,5)+5*ff(k,4)*f+10*ff(k,3)*ff(f,2)}
    return R(u[choice],ff(n,int(choice[1])))

def exact_counts(n,k,i):
    # Counts in the original sample space, using inclusive integer comparisons.
    upper=lower=total=0
    for t in range(max(0,k-n+i),min(i,k)+1):
        w=comb(i,t)*comb(n-i,k-t)
        if n*t>=i*k: upper+=w
        if n*t<=i*k: lower+=w
        total+=w
    require(total==comb(n,k))
    return upper,lower

def finite():
    counts=Counter()
    ex={(18,7):(31824,{3:10374,13:10296}), (12,5):(792,{10:252,5:246}), (10,4):(210,{3:70})}
    for n in [*range(2,76),100,120,128,129,130,131,150,200]:
        for k in range(1,n+1):
            if n>75 and min(k,n-k)*2 not in [n,n-1] and not any(abs(k-n*p)<=1 for p in edges+[1-x for x in edges]): continue
            counts['pairs']+=1
            r=min(k,n-k)
            p=R(r,n)
            if n<60 and k==r and a<p<h and p!=b: counts['required']+=1
            if n<60: counts['under60']+=1
            total=comb(n,k)
            table={i:exact_counts(n,k,i) for i in range(1,n+1)}
            require(table[n]==(total,total))
            require(all(table[i][0]==table[n-i][1] for i in range(1,n)))
            best=min(x for x,y in table.values())
            if r==0:
                require(best==total)
                continue
            candidates={}
            for opt in proposal(p):
                i=int(opt[1])
                if opt[0]=='L': i=n-i
                if k!=r: i=n-i
                require(1<=i<n)
                candidates[i]=formula(n,r,opt)*total
                require(table[i][0]==candidates[i], (n,k,i,opt))
            require(min(candidates.values())==best,(n,k,candidates,best))
            if n>3*k:
                require(best==min(comb(n-1,k-1),comb(n-3,k)))
            if k==r and c<p<h and n>=60:
                require(table[3][0]>table[5][0])
            if (n,k) in ex:
                count,choices=ex.pop((n,k))
                require(count==total and min(choices.values())==best)
                require(all(table[i][0]==v for i,v in choices.items()))
            # Strict upper exceedance is the complement of a lower tail.
            require(total-best==max(total-y for x,y in table.values()))
            if n<60:
                # Check the fixed-threshold reformulation directly for all s in 1..k.
                require(total-best==max(sum(comb(i,t)*comb(n-i,k-t) for t in range(s,min(i,k)+1))
                    for s in range(1,k+1) for i in [(n*s-1)//k]))
    require(not ex and counts['required']==402)
    print('original sample space and optimizer checks',dict(counts))

def identities():
    # Integer interpolation grids, with strictly more nodes than the degree in each variable.
    for k in range(6,13):
        for n in range(20,27):
            f=n-k
            require(k*k*(3*n-2*k)*(n-1)*(n-2)-n*n*(ff(k,3)+3*ff(k,2)*f)==k*f*(n-2*k)*(3*n-2))
            require((formula(n,k,'U3')-formula(n,k,'U5'))*ff(n,5)==3*ff(k,2)*ff(f,2)*(f-k))
            for i in range(3,6):
                for m in range(3):
                    B=n-i-k+m
                    require(2*(i-m)*(k-m)-(m+1)*(B+1)==(m-1)*(B-1)+2*(i*k-n*m-1))
        G=lambda n: ff(n-k,3)-k*ff(n-1,2)
        require(G(4*k)==k*(k-1)*(11*k-4))
        require(G(3*k+1)==-k*(k-1)*(k-2))
    f=lambda x:(x-1)**3-x*x
    require(f(R('3.1478985'))<0<f(R('3.1478995')))
    # One-sided limits, counting the accepted binomial outcomes at p=2/5.
    for i,ts,v in [(3,[2,3],1100),(5,[0,1],1053),(2,[0],1125),(5,[3,4,5],992)]:
        require(sum(comb(i,t)*c**t*(1-c)**(i-t) for t in ts)==R(v,3125))
    print('polynomial identities, limiting constants and root rounding OK')

if __name__=='__main__':
    identities()
    check_caps()
    finite()
    polynomials()
