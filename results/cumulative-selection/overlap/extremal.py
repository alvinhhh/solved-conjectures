"""Exact construction and a limit on certificate (4) for fixed w, q, c."""
from fractions import Fraction
from math import lcm
from check import H, STRONG, verify


def coefficients(rows, ratio):
    """Linear margins for the partition using the pair (4,5) when possible."""
    W,Q,C,_=zip(*rows)
    n=len(rows)
    N,D=ratio.numerator,ratio.denominator
    if not (n>=6 and C[4]<W[3]):
        raise AssertionError('extremal.py failed at check 12')
    columns=[]
    for j in range(n):
        # It suffices to evaluate the linear forms on the coordinate vectors.
        v=[int(i==j) for i in range(n)]
        d=[v[i]-v[i+1] for i in range(n-1)]
        a=[(W[i+1]-C[i])*v[i+1]-(W[i]-C[i])*v[i] for i in range(n-1)]

        def loss(i,w,x):
            return d[i]*(H(w-x)-H(min(w,C[i])-x))

        col=[]
        for i,w in enumerate(W):
            B=v[i]*H(w)+sum(d[h]*H(C[h]) for h in range(i))
            forced=sum(a[h]*Q[h] for h in range(i))
            if i>=5:
                forced+=a[4]-a[3]
            if i<n-1:
                forced+=loss(i,w,Q[i]-1)
            if i<n-2:
                forced+=loss(i+1,w,Q[i+1])
            col.append(N*forced-(N-D)*B)
        columns.append(col)
    return list(zip(*columns))


def solve(M,rhs):
    """Fraction-free elimination for Mx = rhs."""
    n=len(M)
    u=[list(r)+[rhs[i]] for i,r in enumerate(M)]
    prev=1
    for i in range(n):
        if not u[i][i]:
            j=next(j for j in range(i+1,n) if u[j][i])
            u[i],u[j]=u[j],u[i]
        p=u[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n+1):
                a=u[j][k]*p-u[i][k]*u[j][i]
                if not (a%prev==0):
                    raise AssertionError('extremal.py failed at check 51')
                u[j][k]=a//prev
            u[j][i]=0
        prev=p
    x=[0]*n
    for i in range(n-1,-1,-1):
        x[i]=Fraction(u[i][-1]-sum(u[i][j]*x[j] for j in range(i+1,n)),u[i][i])
    if not (all(sum(z*y for z,y in zip(row,x))==rhs[i] for i,row in enumerate(M))):
        raise AssertionError('extremal.py failed at check 58')
    return x


def improved():
    rows=STRONG[2]
    r=Fraction(1663932054,10**9)
    x=solve(coefficients(rows,r),[0]+[w*w for w,_,_,_ in rows[1:]])
    if not (min(x)>0 and x[0]==r*x[1]):
        raise AssertionError('extremal.py failed at check 66')
    x=[t/x[1] for t in x]
    # Round at a fixed scale, then check every integer inequality afresh.
    scale=10**12
    data=tuple((*row[:3],round(z*scale)) for row,z in zip(rows,x))
    result=r.numerator,r.denominator,data
    if not (result==STRONG):
        raise AssertionError('extremal.py failed at check 72')
    verify(result,show=False)
    return result


def obstruction():
    r=Fraction(1663932055,10**9)
    M=coefficients(STRONG[2],r)
    y=solve(list(zip(*M)),[-1]+[0]*(len(M)-1))
    if not (min(y)>0):
        raise AssertionError('extremal.py failed at check 81')
    scale=lcm(*(v.denominator for v in y))
    weights=[int(v*scale) for v in y]
    if not (all(sum(w*c for w,c in zip(weights,col))==-scale*int(j==0)
               for j,col in enumerate(zip(*M)))):
        raise AssertionError('extremal.py failed at check 84')
    print('Positive weighted sum verified for',r,'using',len(y),'deadlines.')


if __name__=='__main__':
    sample=improved()
    verify(sample)
    print('Levels:',[row[3] for row in sample[2]])
    obstruction()
