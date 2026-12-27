"""Check printed certificates and exercise the all-horizon argument on examples."""

from fractions import Fraction
from pathlib import Path
import re

import barrier
import check
import coupled


def H(x):
    return x*(x+1)//2 if x>0 else 0


def margins(N, D, w, q, c, v, pairs):
    """Evaluate the displayed loss formulas, with zero-based pair starts."""
    result = []
    benchmarks = []
    bonus = 0
    prior = 0
    for j, k in enumerate(w):
        benchmark = v[j]*H(k)+bonus
        benchmarks.append(benchmark)
        loss = prior
        if j+1 < len(w):
            drop = v[j]-v[j+1]
            diff = (w[j+1]-c[j])*v[j+1]-(k-c[j])*v[j]
            if not (diff >= 0):
                raise AssertionError('audit.py failed at check 29')
            loss += drop*(H(k-q[j]+1)-H(c[j]-q[j]+1))
            if j in pairs:
                t = q[j+1]
                loss += (v[j+1]-v[j+2])*(H(k-t)-H(min(k,c[j+1])-t))
            bonus += drop*H(c[j])
            prior += q[j]*diff+drop*H(q[j]-c[j]-1)
        result.append(N*loss-(N-D)*benchmark)
    if not (min(result)>0):
        raise AssertionError('audit.py failed at check 37')
    return tuple(result), tuple(benchmarks)


def read_tables():
    proof = Path(__file__).with_name('PROOF.md').read_text()
    small = [line for line in proof.splitlines() if re.match(r'^\| [1-5] \|',line)]
    small = [tuple(map(int,re.findall(r'\d+',line.replace('—','0')))) for line in small]
    i,w,c,v,q,b,u,g = map(tuple,zip(*small))
    N,D,W,Q,V,C = check.SMALL
    if not ((w,q,c[:-1],v) == (W,Q,C,V)):
        raise AssertionError('audit.py failed at check 47')
    if not ((g,b) == margins(N,D,W,Q,C,V,())):
        raise AssertionError('audit.py failed at check 48')
    if not (g == tuple(D*x-N*y for x,y in zip(b,u))):
        raise AssertionError('audit.py failed at check 49')
    blocks = re.findall(r'~~~text\n(.*?)~~~',proof,flags=re.S)
    if not (min(Fraction(x,y) for x,y in zip(b,u)) == Fraction(915,563)):
        raise AssertionError('audit.py failed at check 51')
    initial = blocks.pop(0).replace(',\n',', ').splitlines()
    printed = [tuple(map(int,line.split(' = ')[1].split(','))) for line in initial]
    rows = [[0]+[0 if t>deadline else V[next(h for h in range(i+1)
             if h==i or t<=C[h])] for t in range(1,W[-1]+1)]
            for i,deadline in enumerate(W)]
    bounds, actual = [], []
    for k in range(1,W[-1]+1):
        bounds.append(sum(max(sum(row[t:k+1]) for row in rows) for t in range(1,k+1)))
        actual.append(V[0]+sum((t-1)*rows[-1][t] for t in range(2,k+1)))
    if not (printed == [tuple(bounds),tuple(actual)]):
        raise AssertionError('audit.py failed at check 61')
    if not (max(Fraction(x,y) for x,y in zip(bounds,actual)) == Fraction(915,563)):
        raise AssertionError('audit.py failed at check 62')
    singles = []
    for entry in (check.SHARP, check.EXTENDED, check.MEDIUM, check.LARGE):
        N,D,w,q,v = entry[:5]
        c = entry[5] if len(entry)==6 else tuple(t-1 for t in q[:-1])
        singles.append((N,D,w,q,c,v,()))
    records = (coupled.STRONG,coupled.PAIR,*singles)
    if not (len(blocks) == len(records)):
        raise AssertionError('audit.py failed at check 69')
    for block,record in zip(blocks,records):
        fields = {}
        for line in block.replace(',\n',', ').splitlines():
            k,values = line.split(' = ')
            fields[k] = tuple(map(int,values.split(',')))
        N,D,w,q,c,v,pairs = record
        if not (fields['w']==w and fields['q']==q and fields['v']==v):
            raise AssertionError('audit.py failed at check 76')
        if not (fields.get('c',tuple(t-1 for t in q[:-1]))==c):
            raise AssertionError('audit.py failed at check 77')
        if not (fields.get('pair starts',())==tuple(j+1 for j in pairs)):
            raise AssertionError('audit.py failed at check 78')
        if not (fields['margins']==margins(*record)[0]):
            raise AssertionError('audit.py failed at check 79')
    companion = Path(__file__).with_name('DEADLINES.md').read_text()
    block = re.search(r'~~~text\n(.*?)~~~',companion,flags=re.S).group(1)
    if not (tuple(map(int,block.split(','))) == barrier.small):
        raise AssertionError('audit.py failed at check 82')
    print('All seven printed lower certificates and the potential table agree. Exact optimum for n=37 is 915/563.')


def test_policy(data):
    """Construct a sorted word and check the ratio at every integer horizon."""
    _,_,w,_,v,c = data
    N,D = barrier.R.as_integer_ratio()
    if not (all(c[j]>=w[j-1] for j in range(1,len(c)))):
        raise AssertionError('audit.py failed at check 90')
    p = 0
    prior = bonus = total = 0
    optimum = 0
    chosen = []
    worst = (Fraction(0), 0)
    for j,deadline in enumerate(w):
        a = w[j-1] if j else 0
        value = v[j]
        drop = value-v[j+1] if j+1<len(v) else 0
        cutoff = c[j] if j<len(c) else deadline
        if j:
            olddrop = v[j-1]-value
            width = a-c[j-1]
            start = a+(olddrop*width+value-1)//value
        else:
            start = 1
        if not (a < start <= deadline):
            raise AssertionError('audit.py failed at check 107')
        q = p if drop else deadline
        for k in range(start,deadline+1):
            available = (N-D)*(value*H(k)+bonus)-N*(prior-value*p*(deadline-k))
            if not (available>=0):
                raise AssertionError('audit.py failed at check 111')
            while N*drop*(H(k-q)-H(min(k,cutoff)-q)) > available:
                q += 1
            if not (q<=deadline):
                raise AssertionError('audit.py failed at check 114')
        chosen.append(q)
        oldopt = optimum
        for k in range(a+1,deadline+1):
            total += value*(k-p)
            if k>cutoff:
                total -= drop*max(0,k-q)
            # For earlier slots, count how many switch from type j-1 to type j.
            t = k-a
            optimum = oldopt+value*H(t)
            if j:
                switch = min(width-1,(value*t)//olddrop)
                optimum += switch*value*t-olddrop*H(switch)
                optimum += (c[j-1]+1)*max(0,value*t-olddrop*width)
            if k>=start:
                if not (optimum==value*H(k)+bonus):
                    raise AssertionError('audit.py failed at check 129')
            if not (D * optimum <= N * total):
                raise AssertionError((j, k))
            if optimum*worst[0].denominator > total*worst[0].numerator:
                worst = Fraction(optimum,total), k
        if drop:
            diff = (w[j+1]-cutoff)*v[j+1]-(deadline-cutoff)*value
            prior += q*diff+drop*H(q-cutoff-1)
            bonus += drop*H(cutoff)
        p = q
    print(f'Separated-cutoff policy on n={sum(w)} passed all {w[-1]} active horizons. Its ratio is {worst[0]} at {worst[1]}.')
    return chosen


if __name__=='__main__':
    read_tables()
    for example in (check.SMALL, check.EXTENDED, check.SHARP):
        test_policy(example)
