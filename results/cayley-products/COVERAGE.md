# Finite verification for three-row grids

Run `python3 -IB independent.py` with Python 3.10 or later. The program uses only the standard library.

For a host of order $N$ and degree $d$, the degree-four grid vertex and the degree sum give $4\le d<N$ and $dN$ even. The omitted vertices span
$$
\frac{d(N-6s)+10s-6}{2}\ge 0
$$
edges, since the image has $3s$ vertices and $5s-3$ edges. Within $3s\le N\le 4s+3$, the finite checks take every degree for $s=3$ and degree six for $s\ge4$. In the latter case $N\ge 13s/3+1$, hence $s\le6$. The eligible orders are 12 through 15 and 19, 23, 27. By abelian group classification the squarefree orders are cyclic. At 12 the two choices are cyclic and $C_2\times C_6$, and at 27 the partitions of three give $C_{27}, C_3\times C_9, C_3^3$.

Addition is componentwise modulo the factors. Taking $0<x\le -x$ in index order selects one representative per nonzero inversion orbit. Including or excluding each orbit gives every inverse-closed set of size $d$ once. A remaining quota exceeding twice the remaining orbit count is impossible. With $h$ singleton and $p$ doubleton orbits the program also checks distinctness, validity and the count $\sum_{k=0}^{\lfloor d/2\rfloor}\binom pk\binom h{d-2k}$.

Each translation orbit has exactly one map taking $(0,0)$ to zero. The initial column ranges over all ordered induced paths $(0,b,c)$. For each later column, a row must use an open neighbor of its predecessor and avoid the closed neighborhoods of the other two predecessors and of all earlier columns. These conditions enforce exactly the required edges and distinctness across columns. For each possible new middle vertex the two endpoints must be neighbors of it and lie outside each other's closed neighborhoods. This gives exactly the ordered induced columns. Induction shows each normalized embedding occurs once, since its sequence of columns is unique.

Every leaf is checked again for domain, corner, injectivity and every pair's difference against grid distance one. The multiset of full maps with their groups and connection sets must equal the distinct images of $i+4j$ modulo 15 under multiplication by units, independent axis signs and axis exchange, each with multiplicity one. Reflections give precisely those signs after resetting the corner. This comparison detects omissions, duplicates and additional maps, including any success outside the square case.
