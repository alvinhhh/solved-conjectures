"""Direct weighted check, using only the multipliers from barrier.py."""
import barrier
from fractions import Fraction

B = 10**12
N, D = 1663991890, 1000000000
delta = 430576214500

def H(x):
    return max(0,x)*max(0,x+1)//2

def multipliers(m,paired):
    rows = barrier.rowsn(m)
    state = (B*(N-D),[])
    ts = []
    for i,((w,q,_),(u,_,_)) in enumerate(zip(rows,rows[1:]),1):
        state = barrier.step(state,i,w,q,u,paired)
        if state is None: break
        ts.append(state[1][-1][1])
    k = len(ts)+1
    if not (5<k<len(rows)):
        raise AssertionError('dual.py failed at check 21')
    # Construct integer weights with y_i / sum_{j>i} y_j = t_i.
    y = [0]*k
    y[-1] = total = B**(k-1)
    for i in reversed(range(k-1)):
        y[i],rem = divmod(ts[i]*total,B)
        if not (rem==0 and y[i]>=0):
            raise AssertionError('dual.py failed at check 27')
        total += y[i]
    return rows[:k],y

def check(m,paired):
    rows,y = multipliers(m,paired)
    w,q,_ = zip(*rows)
    k = len(rows)
    if not (w[3]==13 and all(x<z for x,z in zip(w,w[1:]))):
        raise AssertionError('dual.py failed at check 35')
    if not (all(0<a<=b for a,b in zip(q,w))):
        raise AssertionError('dual.py failed at check 36')
    if not (all(x<z for x,z in zip(q,q[1:]))):
        raise AssertionError('dual.py failed at check 37')
    p = [x*B for x in q]
    if paired:
        if not (delta*sum(y[4:])<=B*sum(y[5:])):
            raise AssertionError('dual.py failed at check 40')
        p[3] -= delta
        p[4] += B
    U = 0
    prefix = 0
    for i in range(k):
        if i:
            U += p[i-1]*(w[i]-w[i-1])
        prefix += y[i]*(N*U-B*(N-D)*H(w[i]))
        suffix = sum(y[i+1:])
        low,high = q[i]-1,w[i]-1
        if i==4:
            if paired: high=12
            else: low=13
        if not (low<=high):
            raise AssertionError('dual.py failed at check 54')
        prior = [(a,b) for a,b in zip(w[:i],y[:i]) if a>q[i]]
        def coefficient(c):
            own = y[i]*(H(w[i]-q[i]+1)-H(c-q[i]+1))
            extra = sum(b*(H(a-q[i])-H(min(a,c)-q[i])) for a,b in prior)
            later = suffix*(N*(U-(w[i]-c)*p[i])-B*(N-D)*H(c))
            return prefix+N*B*(own+extra)+later
        splits = sorted({low,high}|{a for a,b in prior if low<a<high})
        best = coefficient(low)
        for left,right in zip(splits,splits[1:]):
            # Each piece has nonincreasing forward differences.
            while left<right:
                mid = (left+right)//2
                if coefficient(mid+1)>coefficient(mid):
                    left = mid+1
                else:
                    right = mid
            best = max(best,coefficient(left))
        if not (best <= 0):
            raise AssertionError((m, paired, i + 1, best))
    if not (prefix<0):
        raise AssertionError('dual.py failed at check 73')
    return k

if __name__=='__main__':
    if not (check(60,False)==12):
        raise AssertionError('dual.py failed at check 77')
    if not (check(60,True)==61):
        raise AssertionError('dual.py failed at check 78')
    if not ([r[:2] for r in barrier.rowsn(46)[:61]]==[r[:2] for r in barrier.rowsn(60)[:61]]):
        raise AssertionError('dual.py failed at check 79')
    short = [check(m,True) for m in range(46)]
    print('Direct weighted inequalities verified for both prefixes and 46 endings.')
    print('Shorter ends',short)
