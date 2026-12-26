# One fifth of the entries in a transversal can be forced

**Theorem.** For any nonnegative integers $a,b$ with $N=10a+17b>0$, there is a Latin square of order $n=2N$ with a transversal and at least $4a+7b$ cells common to all transversals. In particular, every even $n\ge288$ admits at least $\lceil n/5\rceil$ such cells, and in fact at least $\lceil(7n-64)/34\rceil$.

Indeed, for $N\ge144$ choose $0\le a\le16$ with $10a\equiv N\pmod {17}$. Then $N-10a\ge-16$ is a multiple of 17, hence nonnegative. Now $4a+7b=n/5+b/5=(7n-4a)/34$.

## The displacement test

Index everything from zero. Start with addition modulo $n$ and write the new square as
$L(r,c)=r+c+D(r,c)\pmod n$ for integer displacements $D$. The displacement observation of [Ghafari and Wanless](https://arxiv.org/pdf/2607.17547v2#page=6) follows by summing over a transversal. Each of the rows, columns and symbols contributes $n(n-1)/2$, so the displacement sum is $N\pmod n$. We will have
$$
\sum_r \min_c D(r,c)>-N,\qquad \sum_r\max_c D(r,c)=N .
$$
Thus every transversal takes a maximum in every row. A row with exactly one maximum pins that cell, once we exhibit a transversal.

## Two bands

A band starting in row $o$ and aligned at column $h$ replaces $k$ consecutive rows by
$$
L(o+i,c)=o+c+B_i[(c-h)\bmod n]\pmod n,\qquad 0\le i<k .
$$
Thus $D=B_i-i$ on row $o+i$. In the tables, a string $P$ supplies the digits at indices $0\le x<|P|$. At later indices use $T[x\bmod2]$, with the parity taken from the **absolute index in the string**, including the prefix. The last three columns give the minimum, maximum and a position attaining the maximum. A star marks a unique maximum.

```
width 10, k=6
i  P      T    min max  x
0  01300  02    0   3   2*
1  12252  40    0   5   3*
2  20111  11    0   2   0*
3  45023  24    0   5   1*
4  34534  35    3   5   5
5  53445  53    3   5   4

width 17, k=9
i  P             T    min max  x
0  120300202020  20    0   3   3*
1  012222520404  04    0   5   6*
2  201111111111  11    0   2   0*
3  445044034242  42    0   5   2*
4  534453453633  53    3   6   9*
5  363568346367  37    3   8   5*
6  756675668556  75    5   8   8*
7  888837885885  86    3   8  10
8  677786777778  68    6   8  11
```

For each width $w$, the sum of maximum displacements is $w$ and the sum of minimum displacements is $1-w$, by subtracting $k(k-1)/2$ from the two digit sums. The numbers of unique maxima are 4 and 7.

Here is the whole finite Latin check. For each band use length $2w$, the smallest order in which we need that band.

```
for x = 0,...,2w-1:
    check that sorted(B[i][x] for i in range(k)) equals [0,...,k-1]
    for i = 0,...,k-1 and t = 1,...,k-1:
        check B[i][x] - B[i][(x+t) mod (2w)] != t
```

The checks hold by substitution in the tables. Every cyclic window of $k$ successive digit columns at any larger even length already occurs at $2w$. The periodic part has length at least $k+1$ there, giving both parities of a window entirely in the tail, and both joins with the prefix are unchanged. The first check preserves each column's symbol set. For a row collision, order the two columns with the larger digit first. Their forward cyclic distance would be the positive difference of the digits, at most $k-1$, excluded by the second check.

## Placing the bands and the transversal

Write $N$ as an ordered sum of $a$ widths 10 and $b$ widths 17 in any order. For a width $w$ following widths with total $p$, use the following intervals for **both** rows and columns. They are written in local coordinates, with the indicated base added to obtain global indices.

| Interval | Base | Ordinary width | Last width |
|---|---:|---:|---:|
| A | $p$ | $0,\ldots,w-1$ | $0,\ldots,w$ |
| B | $N+p$ | $1,\ldots,w$ | $1,\ldots,w-1$ |

The A intervals partition $0,\ldots,N$, and the B intervals partition $N+1,\ldots,2N-1$. Exactly one interval in each pair contains local index $w$. Put the band in **that** interval, with row origin $u=w-k+1$ and column origin $v=5$ for width 10 or $v=6$ for width 17. Add the base to both $u,v$ to obtain $o,h$. Other rows are unchanged. The bands are disjoint and the displacement bounds follow by addition.

For each interval the following list gives the chosen local columns in increasing local row order.

```
10 ordinary
 A  1 4 0 6 7 8 2 3 9 5
 B  2 4 1 3 7 8 5 6 10 9
10 last
 A  1 3 0 2 4 7 8 5 6 10 9
 B  2 5 3 7 9 4 6 1 8
17 ordinary
 A  2 0 1 3 10 5 7 4 11 6 8 13 15 12 9 14 16
 B  4 2 5 3 7 10 13 1 9 12 6 8 15 11 14 16 17
17 last
 A  2 0 3 4 7 1 10 13 5 9 12 6 8 15 11 14 16 17
 B  3 1 11 4 5 6 2 7 9 13 8 12 14 15 10 16
```

Each list permutes its interval. On every band the selected columns minus $v$ give exactly the $x$ column of its digit table. To check symbols, for local row $i$ and selected local column $c$ form $i+c+D$ with the corresponding displacement. The A and B lists respectively give the following integers.

```
10 ordinary
 A  1 5 2 9 11 13 8 10 17 14
 B  3 6 4 7 15 18 12 16 20 19
10 last
 A  1 4 2 5 8 15 18 12 16 20 19
 B  3 7 6 11 14 10 13 9 17
17 ordinary
 A  2 1 3 6 14 10 13 11 19 15 18 24 27 25 23 29 32
 B  5 4 8 7 12 16 20 9 21 26 17 22 30 28 31 33 34
17 last
 A  2 1 5 7 11 6 16 20 13 21 26 17 22 30 28 31 33 34
 B  4 3 14 8 10 12 9 15 18 23 19 24 27 29 25 32
```

In each case the two lists together permute $1,\ldots,2w$. Twice the base is $2p$ modulo $n$ for both intervals. Consequently the actual symbols run once through $1,\ldots,2N$ modulo $n$ across the paired intervals. This proves that the chosen cells are a transversal, and the displacement test gives the asserted pins. ∎

The companion [verify.py](verify.py) checks the construction directly.
