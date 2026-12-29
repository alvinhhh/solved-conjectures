"""Rebuild just the printed table by name and use the original forward verifier."""
import re
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO

root = Path(__file__).resolve().parent
source = root / 'blocks.py'
if not (sha256(source.read_bytes()).hexdigest() == 'afab72eb09f39e760fb26a9fe4aec5bd1f5e0292cf3852bbb3c63a578b15956f'):
    raise AssertionError('crosscheck.py failed at check 11')
verify = run_path(str(source))['verify']
proof = (root / 'CUTOFF.md').read_text()
sizes = {21:30,28:40,35:50,36:52,38:55,43:62,45:65,54:78}
count = 0
for line in proof.splitlines():
    if not re.match(r'^\| [0-9]+ \|',line):
        continue
    _, n,e,words,tail,_ = (s.strip(' `') for s in line.split('|'))
    n,e = int(n),int(e)
    if not (n not in sizes):
        raise AssertionError('crosscheck.py failed at check 21')
    sizes[n] = e
    G = {}
    def join(a,b):
        if not (a!=b and b not in G.get(a,set())):
            raise AssertionError('crosscheck.py failed at check 25')
        G.setdefault(a,set()).add(b)
        G.setdefault(b,set()).add(a)
    rows = words.split()
    for i,w in enumerate(rows):
        for j in range(5):
            join((i,j),(i,j+1))
        join((i,5),((i-1)%len(rows),0))
        for j,c in enumerate(w):
            join(c,(i,j+1))
    if ' ' in tail:
        for i,s in enumerate(tail.split()):
            for c in s:
                join(c,('v',i))
        if n in (39,46):
            join(('v',0),('v',1))
    else:
        for i,c in enumerate(tail):
            join(('v',i),('v',(i+1)%len(tail)))
            if c!='-':
                join(c,('v',i))
    for u,v in ('AB','CD','EF'):
        if u in G:
            join(u,v)
    if not (len(G)==n and sum(map(len,G.values()))==2*e):
        raise AssertionError('crosscheck.py failed at check 49')
    # The forward verifier sorts the vertex names, so use unique strings.
    with redirect_stdout(StringIO()):
        if not (verify({repr(u):set(map(repr,vs)) for u,vs in G.items()})):
            raise AssertionError('crosscheck.py failed at check 52')
    count += n*(n-1)//2-e
if not (count==16036):
    raise AssertionError('crosscheck.py failed at check 54')
for key,expr in re.findall(r'(\d+)&=&([0-9+]+)',proof):
    k = int(key)
    terms = [int(x) for x in expr.split('+')]
    if not (k not in sizes and sum(terms)==k):
        raise AssertionError('crosscheck.py failed at check 58')
    sizes[k]=sum(sizes[x] for x in terms)
printed = [int(x) for x in re.findall(r'\d+',proof.split('begin{array}{rrrrrrrrrrrr}')[1].split('end{array}')[0])]
if not (printed==[sizes[n] for n in range(34,70)]):
    raise AssertionError('crosscheck.py failed at check 61')
if not (all((1025*n+717)//718 <= sizes[n] <= (1025*n+717)//718+1 for n in range(34,70))):
    raise AssertionError('crosscheck.py failed at check 62')
print('Forward verification of the printed graphs passed:',count,'insertions.')
print('The printed decompositions and all 36 sizes agree.')
