"""Direct checks for the two-interval Latin square construction."""
from itertools import product
P={
10: ('01300','12252','20111','45023','34534','53445'),
17: ('120300202020','012222520404','201111111111','445044034242','534453453633','363568346367','756675668556','888837885885','677786777778')
}
T={
10: ('02','40','11','24','35','53'),
17: ('20','04','11','42','53','37','75','86','68')
}
# (width, is_last) -> (band interval, row origin, column origin, first and second permutations)
REC={
(10,False):(1,4,4,(1,4,0,6,7,8,2,3,9,5),(1,3,0,2,6,7,4,5,9,8)),
(10,True):(0,5,5,(1,3,0,2,4,7,8,5,6,10,9),(1,4,2,6,8,3,5,0,7)),
(17,False):(1,8,5,(2,0,1,3,10,5,7,4,11,6,8,13,15,12,9,14,16),(3,1,4,2,6,9,12,0,8,11,5,7,14,10,13,15,16)),
(17,True):(0,9,6,(2,0,3,4,7,1,10,13,5,9,12,6,8,15,11,14,16,17),(2,0,10,3,4,5,1,6,8,12,7,11,13,14,9,15)),
}

def check(test,msg):
    if not test:raise ValueError(msg)

def rows(b,n):
    return [tuple(int(p[x]) if x<len(p) else int(t[x%2]) for x in range(n)) for p,t in zip(P[b],T[b])]

def verify(seq):
    N=sum(seq); n=2*N
    target=list(range(n))
    D=[[0]*n for _ in target]
    C=[]; C2=[]
    p=0
    for j,b in enumerate(seq):
        last=j==len(seq)-1
        a,u,v,f,g=REC[b,last]
        x=p+(N+1)*a
        C.extend(p+y for y in f); C2.extend(p+N+1+y for y in g)
        H=rows(b,n)
        for i,r in enumerate(H):
            D[x+u+i]=[r[(c-x-v)%n]-i for c in target]
        p+=b
    C+=C2
    L=[[(r+c+d)%n for c,d in enumerate(row)] for r,row in enumerate(D)]
    check(all(sorted(row)==target for row in L),'row')
    check(all(sorted(col)==target for col in zip(*L)),'column')
    check(sorted(C)==target and sorted(L[r][c] for r,c in enumerate(C))==target,'transversal')
    check(sum(map(min,D))>-N and sum(map(max,D))==N,'bounds')
    q=sum(row.count(max(row))==1 for row in D)
    check(q==sum({10:4,17:7}[b] for b in seq) and 5*q>=n,'pins')
    return q

if __name__=='__main__':
    for l in range(1,5):
        for seq in product(P, repeat=l):verify(seq)
    print('All 30 ordered sequences of lengths 1 through 4 passed.')
    for a in range(17):
        seq=[10]*a+[17]*10
        verify(seq)
    print('All 17 residues mod 17 passed with ten 17-tiles.')
