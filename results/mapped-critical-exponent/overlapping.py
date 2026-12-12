"""Check overlapping circular boundary sets and maximal rays, with multiplicities."""
from collections import Counter
from itertools import combinations_with_replacement, product


def cases(m, q):
    tilings = []
    for mask in range(1, 2**m):
        pos = [i for i in range(m) if mask >> i & 1]
        tilings.append(tuple(zip(pos,pos[1:]+[pos[0]+m])))
    outputs = []
    for letters in product('01',repeat=m):
        s = ''.join(letters)
        rays = [s[i:]+s[:i] for i in range(m)]
        if s == max(rays):
            p = next(i for i in range(1,m+1) if rays[i%m]==s)
            outputs.append((s*2,rays,p))
    results = Counter()
    for tracks in combinations_with_replacement(tilings,q):
        intervals = sum(tracks,())
        mult = Counter(i for i,j in intervals)
        c = max(mult.values())
        if c==1 or c==q:
            continue
        M = max(j-i for i,j in intervals)
        for doubled,rays,p in outputs:
            results['cases'] += 1
            types = {doubled[i:j] for i,j in intervals}
            n = len(types)
            if q <= (n-1)*c:
                if p >= 2*M:
                    results['long_period'] += 1
                continue
            results['above_bound'] += 1
            assert p < 2*M
            D = {t:max(rays[j%m] for i,j in intervals if doubled[i:j]==t) for t in types}
            cover = {}
            repeated = False
            for i,j in intervals:
                if i!=0 and j<=m:
                    continue
                t = doubled[i:j]
                s = (-i)%m
                assert s < len(t) and D[t] == rays[j%m]
                if t in cover and cover[t]!=s:
                    assert abs(cover[t]-s)%p==0
                    repeated = True
                cover[t]=s
            if repeated:
                results['distinct_offsets'] += 1
                continue
            assert set(cover)==types
            b = max(mult,key=lambda i:rays[i])
            for track in tracks:
                if not any(i==b for i,j in track):
                    continue
                x, = [doubled[i:j] for i,j in track if j%m==b]
                y, = [doubled[i:j] for i,j in track if i==b]
                assert rays[b]==D[x]==(y+D[y])[:m]
                U=x[cover[x]:]+y[:cover[y]]
                assert 0<len(U)<2*M and len(U)%p==0
                assert rays[0]==(U+rays[0])[:m]
            results['boundary_return'] += 1
    return results


if __name__=='__main__':
    counts=Counter()
    for q,limit in ((3,6),(4,5),(5,4)):
        subtotal=sum((cases(m,q) for m in range(2,limit+1)),Counter())
        print('q =',q,dict(subtotal),flush=True)
        counts.update(subtotal)
    print('PASS',dict(counts))
