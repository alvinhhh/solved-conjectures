"""Cross-check the printed data and both weighted sums by reverse recursion."""
from pathlib import Path
from fractions import Fraction
from check import SMALL, STRONG, verify
from barrier import PAIRED, SEPARATE, LIMIT, maximum
from extremal import coefficients, improved, obstruction


def printed_tables():
    text=Path(__file__).with_name('PROOF.md').read_text()
    blocks=[segment.split('~~~',1)[0] for segment in text.split('~~~text')[1:]]
    if not (len(blocks)==2):
        raise AssertionError('crosscheck.py failed at check 12')
    for block,sample in zip(blocks,(STRONG,SMALL)):
        lines=block.strip().splitlines()[1:]
        N,D,rows=sample
        if not (len(lines)==len(rows)):
            raise AssertionError('crosscheck.py failed at check 16')
        for i,(line,row) in enumerate(zip(lines,rows)):
            w,q,c,v=line.split()
            if i==len(rows)-1:
                if not (q==c=='-'):
                    raise AssertionError('crosscheck.py failed at check 20')
                q,c=int(w)+1,w
            if not (tuple(map(int,(w,q,c,v)))==row):
                raise AssertionError('crosscheck.py failed at check 22')
        _,_,margins=verify(sample,False)
        if not (str(min(margins[1:])) in text):
            raise AssertionError('crosscheck.py failed at check 24')
        if not (str(N*6016847-D*10000000) in text):
            raise AssertionError('crosscheck.py failed at check 25')
    if not (Fraction(*STRONG[:2])==Fraction(1663932054,10**9)):
        raise AssertionError('crosscheck.py failed at check 26')
    if not (LIMIT-Fraction(*STRONG[:2])==Fraction(2,10**9)):
        raise AssertionError('crosscheck.py failed at check 27')


def direct_matrix(ratio):
    """Evaluate each level separately by summing the occupied slots."""
    W,Q,C,_=zip(*STRONG[2])
    n=len(W)
    M=coefficients(STRONG[2],ratio)
    N,D=ratio.numerator,ratio.denominator

    def H(x):
        return x*(x+1)//2 if x>0 else 0

    for j,w in enumerate(W):
        counts=list(Q)
        counts[-1]=W[-1]
        if j>=5:
            counts[3]-=1
            counts[4]+=1
        if j<n-1:
            counts[j]-=1
        if not (all(x<=y<=z for x,y,z in zip([0]+counts,counts,W))):
            raise AssertionError('crosscheck.py failed at check 48')
        for level in range(n):
            left=C[level-1] if level else 0
            right=W[level] if j==level else C[level]
            benchmark=H(right)-H(left) if j>=level else 0
            word=0
            for i in range(level,n):
                start=counts[i-1] if i else 0
                end=counts[i]
                lo=min(w,left)
                hi=min(w,W[level] if i==level else C[level])
                word+=H(hi-start)-H(hi-end)-H(lo-start)+H(lo-end)
            if not (M[j][level]==D*benchmark-N*word):
                raise AssertionError('crosscheck.py failed at check 60')


def reverse(weights,paired):
    # For a mask ending at h, sum the slot rewards directly as two triangles.
    W,Q,_,_=zip(*STRONG[2])
    b=len(W)
    N,D=LIMIT.numerator,LIMIT.denominator

    def H(t):
        return t*(t+1)//2 if t>0 else 0

    def count(j,i):
        if i<0:
            return 0
        if i==b-1:
            return W[-1]
        if paired and j>=5 and i in (3,4):
            return Q[i]+(-1 if i==3 else 1)
        return Q[i]-int(i==j)

    # A previous row filled to its deadline admits every next length.
    # Otherwise the next row's length cannot be larger.
    for i in reversed(range(b)):
        terms=[(weights[j],W[j],count(j,i-1),count(j,i)) for j in range(b)]
        values=[]
        if i+1<b:
            threshold=13 if i==4 and not paired else 0
            full=max(suffix[threshold:])
            best=suffix[threshold]
        for h in range(W[i]+1):
            pay=sum(y*(H(min(h,w)-p)-H(min(h,w)-q)) for y,w,p,q in terms)
            current=D*weights[i]*H(h)-N*pay
            if i+1<b:
                if h<threshold:
                    current+=suffix[h]
                else:
                    best=max(best,suffix[h])
                    current+=full if h==W[i] else best
            values.append(current)
        suffix=values
    return suffix[1]


if __name__=='__main__':
    printed_tables()
    direct_matrix(Fraction(*STRONG[:2]))
    direct_matrix(Fraction(1663932055,10**9))
    if not (improved()==STRONG):
        raise AssertionError('crosscheck.py failed at check 108')
    obstruction()
    report=Path(__file__).with_name('LIMIT.md').read_text()
    for weights,paired in ((PAIRED,True),(SEPARATE,False)):
        value=reverse(weights,paired)
        if not (value==maximum(paired)<0 and str(value) in report):
            raise AssertionError('crosscheck.py failed at check 113')
        print('Reverse check:',value)
    print('Tables and comparisons verified.')
