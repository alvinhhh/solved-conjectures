"""Verify the two explicit constructions by a forward search on vertex sets."""

def require(condition, *detail):
    if not condition:
        raise ValueError(detail)


def construct(r):
    # The two cycles have consecutive labels, followed by all the hubs.
    a = 6*r+10
    b, c = a+r, a+r+1
    edges = set()

    def join(i, j):
        edge = tuple(sorted((i, j)))
        require(0 <= edge[0] < edge[1] <= c and edge not in edges, edge)
        edges.add(edge)

    for i in range(r):
        for k in range(5):
            join(6*i+k, 6*i+k+1)
        join(6*i, 6*((i+1) % r)+5)
        join(6*i+1, a+i)
        join(6*i+2, b if i < 3 else a+i)
        join(6*i+3, c if i < 3 else a+i)
        join(6*i+4, a+(i-1) % r)
    for k in range(10):
        join(6*r+k, 6*r+(k+1) % 10)
    join(6*r+1, b)
    join(6*r+5, c)
    for k in range(3):
        join(6*r+2+k, a+k)
        join(6*r+7+k, a+k)
    return c+1, edges


def adjacency(n, edges):
    neighbors = [0]*n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    return neighbors


def paths(neighbors, raised=None):
    # Return the possible last vertices by order, stopping at order eight.
    d = [mask.bit_count()+(v == raised) for v, mask in enumerate(neighbors)]
    allowed = [sum(1 << j for j, y in enumerate(d) if x <= y)
               for x in range(6)]
    out = [mask & allowed[d[v]] for v, mask in enumerate(neighbors)]
    layer = {(1 << v, v) for v in range(len(neighbors))}
    ends = [set()]
    for length in range(1, 9):
        ends.append({v for _, v in layer})
        if length == 8:
            break
        nxt = set()
        for used, v in layer:
            choices = out[v] & ~used
            while choices:
                bit = choices & -choices
                choices -= bit
                nxt.add((used | bit, bit.bit_length()-1))
        layer = nxt
    return ends


def check(r, order, size):
    n, edges = construct(r)
    require((n, len(edges)) == (order, size), n, len(edges))
    graph = adjacency(n, edges)
    d = [mask.bit_count() for mask in graph]
    require([d.count(i) for i in (2, 3, 4)] == [2*r+2, 4*r+8, r+2], d)
    require(all(min(d[i], d[j]) < 4 for i, j in edges), 'hub edge')
    ends = paths(graph)
    require(ends[7] and not ends[8], 'original', n)
    for v in range(n):
        ends = paths(graph, v)
        require(v in ends[7] or ends[8], 'unready', n, v)
    checked = 0
    for i in range(n):
        for j in range(i+1, n):
            if (i, j) in edges:
                continue
            new = adjacency(n, edges | {(i, j)})
            require(paths(new)[8], 'unsaturated', n, i, j)
            checked += 1
    require(checked == n*(n-1)//2-size, 'count', checked)
    print(f'n={n} e={size} independent hubs={r+2} longest=7 ready={n} insertions={checked}')


if __name__ == '__main__':
    check(4, 40, 58)
    check(5, 47, 68)
