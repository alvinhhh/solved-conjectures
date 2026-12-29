"""Ready blocks for the small orders. See the port table in PROOF.md."""
from itertools import pairwise

# order: size, row attachments in order, extra vertices
SMALL = {
    34: (50, "aACb bBDa aCAb bDBa", "ABCD"),
    37: (54, "aABd bAba cBab", "-cAaBd-bcc-dd"),
    39: (57, "cACb cBDa aCAb bDBa accb", "AC BD"),
    40: (59, "aACc bBDa cCAb", "-AaaC-BbbD-DccB"),
    41: (60, "cACb cBDa aCAb bDBa accb", "ABCD"),
    44: (64, "aAAe bBBa cAab dBbc", "-dabce-cdd-ee"),
    46: (67, "cACb cBDa dCAb dDBa accb addb", "AC BD"),
    47: (69, "aADc bBEa cCFb aDAc bEBa cFCb", "ACE BDF"),
    48: (70, "cACb cBDa dCAb dDBa accb addb", "ABCD"),
    50: (72, "dACb dBDa aCAb bDBa aACb cBDd dccc", ""),
    51: (74, "aAAf bBBa cAab dBbc eecd", "-eabcf-dde-ff"),
    52: (75, "aAbf bBca cAdb dBec eefd ffae", "-Aab-Bcd"),
    53: (77, "aADc bBEa cCFb aDAc bEBa cFCb", "-ABC-DEF"),
    61: (88, "dADc dBEa cCFb aDAc bEBa cFCb addb", "-AB-CD-EF"),
    68: (98, "dADc dBEa eCFb eDAc bEBa cFCb addb ceea", "-AB-CD-EF"),
}


def construct(n):
    size, rows, extra = SMALL[n]
    rows = rows.split()
    names = sorted({c for c in ''.join(rows)+extra if c.isalpha()},
                   key=lambda c: (c.isupper(), c))
    hub = {c:i for i,c in enumerate(names)}
    pairs = [hub[c] for c in names if c.isupper()]
    if not (len(pairs)%2 == 0):
        raise AssertionError('supplements.py failed at check 31')
    adj = [set() for _ in range(n)]

    def edge(i,j):
        if not (i != j and j not in adj[i]):
            raise AssertionError('supplements.py failed at check 35')
        adj[i].add(j)
        adj[j].add(i)

    for i,j in zip(pairs[::2],pairs[1::2]):
        edge(i,j)
    base = len(names)
    for i, ports in enumerate(rows):
        if not (len(ports) == 4):
            raise AssertionError('supplements.py failed at check 43')
        start = base + 6*i
        for x,y in pairwise(range(start,start+6)):
            edge(x,y)
        edge(start,base+6*((i+1)%len(rows))+5)
        for j,c in enumerate(ports,1):
            edge(start+j,hub[c])
    tail = list(range(base+6*len(rows),n))
    if n in (39,46,47):
        if not (len(tail)==2):
            raise AssertionError('supplements.py failed at check 52')
        for j,letters in zip(tail,extra.split()):
            for c in letters:
                edge(j,hub[c])
        if n!=47:
            edge(*tail)
    else:
        if not (len(tail) == len(extra)):
            raise AssertionError('supplements.py failed at check 59')
        for i,c in enumerate(extra):
            edge(tail[i-1],tail[i])
            if c != '-':
                edge(tail[i],hub[c])
    if not (all(len(adj[h])==4 for h in hub.values())):
        raise AssertionError('supplements.py failed at check 64')
    if not (sum(map(len,adj)) == 2*size):
        raise AssertionError('supplements.py failed at check 65')
    return adj
