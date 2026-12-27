"""Verification using scores obtained directly from the constant row segments."""
from check import data,construct,N,D

def tri(x):
    return max(x,0)*max(x+1,0)//2

def main():
    rows = data()
    V = construct(rows)
    W,Q,C = zip(*rows)
    b = len(rows)
    # Build constant pieces of the selected row and its cumulative score.
    pieces = []
    benchmarks = []
    totals = []
    for i in range(b):
        stop = 0
        piece = []
        for j in range(i+1):
            end = W[i] if i==j else C[j]
            if end>stop:
                piece.append((stop,end,V[j]))
            stop = end
        pieces.append(piece)
        benchmarks.append(sum((tri(h)-tri(l))*v for l,h,v in piece))
        totals.append(sum((h-l)*v for l,h,v in piece))
    def score(k,p):
        val = 0
        x = 0
        for y,piece in zip(p,pieces):
            if x>=k: break
            for l,h,v in piece:
                if l>=k: break
                t = min(k,h)
                val += v*(tri(t-x)-tri(l-x)-tri(t-y)+tri(l-y))
            x = y
        return val
    if not (all(C[i+2]>=W[i] for i in range(b-2))):
        raise AssertionError('audit.py failed at check 38')
    # Check the minimizing partitions by direct comparison of the only
    # two profitable pair starts, which intersect one another.
    increments = [y-x for x,y in zip(totals,totals[1:])]
    if not (min(increments)>=0):
        raise AssertionError('audit.py failed at check 42')
    saving = {i+1:increments[i]-increments[i+1] for i in range(b-2)
              if C[i+1]<W[i] and increments[i]>increments[i+1]}
    if not (set(saving)=={4,5} and saving[4]>saving[5]):
        raise AssertionError('audit.py failed at check 45')
    margins = []
    for i,w in enumerate(W):
        p = list(Q[:-1])+[W[-1]]
        if i>=5:
            p[3] -= 1
            p[4] += 1
        if i<b-1:
            p[i] -= 1
        if not (all(0<=x<=y for x,y in zip(p,W)) and p==sorted(p)):
            raise AssertionError('audit.py failed at check 54')
        if not (all(x<=c+1 for x,c in zip(p,C))):
            raise AssertionError('audit.py failed at check 55')
        margins.append(D*benchmarks[i]-N*score(w,p))
    if not (margins[0]==0 and min(margins[1:])==9674886493521493827):
        raise AssertionError('audit.py failed at check 57')
    print('Smallest positive direct margin',min(margins[1:]))
    p = [(w+2)//4 for w in W[:-1]]+[W[-1]]
    if not (p[0]==0 and p[1]==1 and p==sorted(p)):
        raise AssertionError('audit.py failed at check 60')
    if not (all(0<=x<=w for x,w in zip(p,W))):
        raise AssertionError('audit.py failed at check 61')
    if not (N*score(1,p)==D*benchmarks[0]):
        raise AssertionError('audit.py failed at check 62')
    z = []
    for i,w in enumerate(W):
        a = W[i-1] if i else 0
        past = benchmarks[i-1] if i else 0
        def gap(k):
            return N*score(k,p)-D*(past+V[i]*(tri(k)-tri(a)))
        pts = sorted({a,w}|{max(x,y) for x,y in zip(p[i:],C[i:]) if a<max(x,y)<w})
        for lo,hi in zip(pts,pts[1:]):
            z.extend([(gap(lo),lo,i),(gap(hi),hi,i)])
            if hi-lo>=2:
                start = gap(lo)
                d = gap(lo+1)-start
                delta = gap(lo+2)-start-2*d
                if not (gap(hi)==start+(hi-lo)*d+tri(hi-lo-1)*delta):
                    raise AssertionError('audit.py failed at check 76')
                if delta>0:
                    step = min(hi-lo,max(0,(-d+delta-1)//delta))
                    z.append((gap(lo+step),lo+step,i))
    if not (min(z)[0]>=0):
        raise AssertionError('audit.py failed at check 80')
    print('Exact all-horizon upper bound verified with',len(z),'candidate evaluations')
if __name__=='__main__':
    main()
