# Removing all defects by changing edges in one set

Retain the notation of [BOUND](PROOF.md). Suppose $U\subseteq B$ has the following two properties.

1. All entries of $D$ with both endpoints outside $U$ vanish.
2. Each $i\in U$ has a vertex $x_i$ outside $U$ whose only neighbor in $U$ is $i$.

Then changing edges only within $U$ turns the graph into a Moore graph of degree $d$ and diameter two. In particular for $d\ge3$ the original graph can exist under these hypotheses only at $d=3,7,57$.

## The change of adjacency matrix

Write $V_0=V\setminus U$ and put $P_{ij}=D_{x_i j}$ for $i,j\in U$. Evaluate $AD=DA$ at $(v,x_j)$, for any $v\in V_0$. This gives
$$
             D_{vj}=\sum_{i\in N(v)\cap U}P_{ji}.
$$
Taking $v=x_i$ proves $P$ symmetric. Each row has sum zero. Since $x_i$ is adjacent to $i$, a positive diagonal entry of $P$ would give a triangle through $x_i$. Its third vertex would have to belong to $U$ by property 1, contradicting property 2. Thus $P_{ii}=0$.

A negative $P_{ij}$ is $-1$ and requires $i,j$ nonadjacent since otherwise $x_i,i,j$ is a path. A positive $P_{ij}$ with $j\ne i$ requires at least two common neighbors of $x_i,j$. Any two such neighbors have positive mutual defect, so at most one lies outside $U$. Only $i$ can lie inside $U$. There are therefore exactly two, one of them $i$, so $P_{ij}=1$ and $i,j$ are adjacent.

Extend $P$ by zero to the remaining entries and set $A'=A-P$. This is the adjacency matrix of a simple $d$-regular graph by the preceding checks. Its defect matrix is
$$
             D'=D-AP-PA+P^2-P .
$$
By the displayed formula for $D_{vj}$ and symmetry of $P$, all entries in the rows of $V_0$ vanish. Regularity gives $A'D'=D'A'$. As $x_i$ still has $i$ as its only neighbor in $U$, row $x_i$ of this identity gives $D'_{i,*}=0$. Thus $D'=0$, so every two distinct vertices are joined by exactly one path of length one or two.

## The degree restriction

Here is the short spectral necessity argument, included to avoid needing an existence or classification result. On the orthogonal complement of the constants the matrix $2A'+I$ has square $(4d-3)I$ and trace $d(d-2)$. For $d\ge3$ this last quantity is positive, so the two possible eigenvalues cannot be irrational conjugates of equal multiplicity. Consequently $a=\sqrt{4d-3}$ is an integer dividing $d(d-2)$. But
$$
                  16d(d-2)=(a^2+3)(a^2-5),
$$
so $a$ divides 15. The positive choices for $d\ge3$ give precisely $3,7,57$ as necessary possibilities.
