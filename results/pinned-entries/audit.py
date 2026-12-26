"""Check the printed tables against the numerical construction."""
from pathlib import Path
import re
from universal import BOUNDARY, SMALL, large, firstcols, lowcols, check
from sharper import PATCH, shortband, params

def proof_tables():
    base=Path(__file__).resolve().parent
    a=(base/'UNIVERSAL.md').read_text().split('```')
    b=(base/'SHARPER.md').read_text().split('```')
    rows=[' '.join(s.split()[-5:]) for s in a[1].splitlines() if re.search(r'\d{4} \d{3} \d{6} \d{3} \d\d$',s)]
    check(rows==sum((list(x) for x in BOUNDARY),[]),'long boundary transcription')
    check(tuple(a[7].strip().splitlines())==SMALL,'short transcription')
    entries={w:[] for w in PATCH}
    for row in b[1].splitlines():
        if row.startswith('w='):
            w1,w2=map(int,re.findall(r'w=(\d+)',row));continue
        match=re.findall(r'\d{5,8} \d{2,3}',row)
        if len(match)==2:entries[w1].append(match[0])
        if match:entries[w2].append(match[-1])
    for w in PATCH:
        for n in (2*w+16,2*w+22,2*w+52):
            X=[list(map(int,(a+b*n)[:n])) for a,b in map(str.split,entries[w])]
            check(X==shortband(w,n),('short table',w,n))
    for row in b[3].strip().splitlines():
        if ' A ' in row:w=int(row.split()[0])
        block=row.split('A' if ' A ' in row else 'B')[1]
        check(tuple(map(int,block.split()))==PATCH[w][2 if ' A ' in row else 3],('local permutation',w))
    print('All long and terminal digit tables and terminal permutations agree.')

def independent():
    for m in (7,13,19,25,31,61,97,151):
        for n in range(4*m,4*m+18,2):
            B=large(m,n)
            for i,row in enumerate(B):
                if max(row)-min(row)>4:raise ValueError('range')
                for t in range(1,5):
                    if any(row[x]-row[(x+t)%n]==t for x in range(n)):raise ValueError('row difference')
            for c in zip(*B):
                check(len(set(c))==m+1 and min(c)==0 and max(c)==m,'col')
            c1=[*range(1,m),0]
            c2=firstcols(m,int(n%3==0))
            c3=list(lowcols(m))
            check(sorted(c3)==list(range(1,2*m)),'second interval columns')
            check(sorted(c2[:-1])==list(range(m)),'first interval columns')
            S=[i+c for i,c in enumerate(c1)]+[2*m+c+r[c] for r,c in zip(B,c2)]+[i+c for i,c in enumerate(c3,1)]
            check(sorted(S)==[*range(1,4*m),4*m+int(n%3==0)],'long formulas')
    for n in range(44,500000,2):
        m,w,b=params(n)
        check(n==4*m+6*b+2*w and m>=7 and m%6==1,'residues')
        p=m-1+b+(w//2-1 if w else 0)
        check(p>=n//4-2 and (n<48 or 5*p>=n),'arithmetic')
    print('72 long bands and all parameter counts through order 499998 passed.')

if __name__=='__main__':


    proof_tables()
    independent()
