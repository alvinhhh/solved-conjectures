# Positive control, part 1: domination check from the definition + decomposition of data/witness45.json. Writes the family U to the file named in argv[1].
import json,os,sys
from itertools import combinations as C
h=os.path.dirname(os.path.abspath(__file__))
raw=json.load(open(h+'/../data/witness45.json'))
V=[str(i) for i in range(9)]+['a','b']
adj=lambda x,y:(x in 'ab')!=(y in 'ab')
D={frozenset(s) for s in raw}
assert len(raw)==len(D)==45 and all(len(s)==4 and s<=set(V) for s in D)
S=[frozenset(s) for s in C(V,4)]; assert len(S)==330
bad=[];mult={}
for s in S:
    k=(s in D)+sum((s-{x}|{y}) in D for x in s for y in V if y not in s and adj(x,y))
    mult[k]=mult.get(k,0)+1
    if not k: bad.append(sorted(s))
print('vertices',len(S),'size',len(D),'undominated',bad,'closed-nbhd multiplicities',dict(sorted(mult.items())))
part=lambda t:{frozenset(int(x) for x in s if x not in 'ab') for s in D if s&{'a','b'}==set(t)}
D0,Da,Db,D2=part(''),part('a'),part('b'),part('ab')
U=Da|Db
F0={frozenset(q) for q in C(range(9),4) if not any(frozenset(t) in U for t in C(q,3))}
R=[frozenset(t) for t in C(range(9),3) if not any(set(t)<=q for q in F0)]
b=45-len(U)-len(F0); own=[*D2,*(D0-F0)]
print('D0,Da,Db,D2',*map(len,(D0,Da,Db,D2)),'Da&Db',len(Da&Db),'u',len(U),'N',len(F0),'F0<=D0',F0<=D0)
print('5N+12u',5*len(F0)+12*len(U),'residual |R|',len(R),'b',b,'witness own cover size',len(own),'uncovered by it',sum(not any(t<=c or c<=t for c in own) for t in R))
ix=lambda t:(lambda a,b,c:c*(c-1)*(c-2)//6+b*(b-1)//2+a)(*sorted(t))
print('U hex %021x'%sum(1<<ix(t) for t in U)); open(sys.argv[1],'w').write('\n'.join(' '.join(map(str,sorted(t))) for t in sorted(U,key=ix))+'\n')
