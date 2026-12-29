"""Exact certificate check for the five constructions in FOUR_SMALL.md."""
from itertools import combinations

# H, high edges, cycles of attachments, open paths of attachments
DATA = {
    (24,35): (4, [(2,3)], ["-0321--1230-", "-1-13020"], []),
    (26,38): (4, [], ["-0231--0221-", "-20113-033"], []),
    (29,42): (5, [(3,4)], ["-0412--2301--0211-"], ["332044"]),
    (31,45): (5, [(3,4)], ["-0411--1432--2340-", "-200-123"], []),
    (33,48): (5, [], ["-0321--1402--2140-", "-34014-323"], []),
}

def check(n, e, H, pairs, cycles, paths):
    edges = set()
    def add(x, y):
        edge = tuple(sorted((x,y)))
        if edge in edges or not 0 <= edge[0] < edge[1] < n:
            raise ValueError(edge)
        edges.add(edge)
    for x,y in pairs:
        add(x,y)
    start = H
    for closed, words in [(True,cycles),(False,paths)]:
        for word in words:
            for i,c in enumerate(word):
                if i:
                    add(start+i-1,start+i)
                if c != '-':
                    if not 0 <= int(c) < H:
                        raise ValueError(word)
                    add(int(c),start+i)
            if closed:
                add(start,start+len(word)-1)
            start += len(word)
    if start != n or len(edges) != e:
        raise ValueError((n,e,start,len(edges)))

    def length(E):
        adj = [set() for _ in range(n)]
        for x,y in E:
            adj[x].add(y)
            adj[y].add(x)
        if len(E) == e and (any(len(adj[x])!=4 for x in range(H)) or
                            any(len(adj[x]) not in (2,3) for x in range(H,n))):
            raise ValueError('wrong degrees')
        layer = {(1<<x,x) for x in range(n)}
        for k in range(1,8):
            layer = {(S|(1<<y),y) for S,x in layer for y in adj[x]
                     if len(adj[x])<=len(adj[y]) and not S&(1<<y)}
            if not layer:
                return k
        return 8

    if length(edges) != 7:
        raise ValueError(('original',n))
    count = 0
    for edge in combinations(range(n),2):
        if edge not in edges:
            if length(edges | {edge}) != 8:
                raise ValueError((n,edge))
            count += 1
    if count != n*(n-1)//2-e:
        raise ValueError(count)
    print(n,e,7*e-10*n,count)

if __name__ == '__main__':
    for ne, data in DATA.items():
        check(*ne,*data)
