# Small orders

**Corollary.** Every even $n\ge16$ admits a Latin square of order $n$ with a transversal and at least $\lfloor n/4\rfloor-2$ cells common to all transversals. Every even $n\ge28$ admits at least $\lceil n/5\rceil$ such cells.

For all even orders from 48 on use [SHARPER.md](SHARPER.md). Below 48 the following counts suffice.

| $n$ | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 36 | 38 | 40 | 42 | 44 | 46 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pins at least | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 7 | 8 | 8 | 8 | 9 | 9 | 10 |

For 28, 34, 40, 44 apply [SHARPER.md](SHARPER.md) with $m=7$ and $(w,b)=(0,0),(0,1),(0,2),(8,0)$ respectively. The other orders are finite certificates in [exceptions.json](exceptions.json), which also includes an order-12 example with two pins.

For each certificate start with addition modulo $n$. In rows $0\le i<k$ use $L(i,c)=c+B_i[c]\pmod n$ where $B$ is the array `band` of $k$ digit rows. If `shift` is an integer $h$, insert a width-3 band from [UNIVERSAL.md](UNIVERSAL.md) at row $k$ and column $h$. The list `C` gives a transversal in increasing row order. The standard-library script [check_exceptions.py](check_exceptions.py) independently constructs all the squares, checks each row, each column, and the transversal, verifies the strict lower displacement bound and equality at the upper bound, and counts rows with a unique maximum. Its only input is the JSON file. Thus the same displacement argument proves the finite cases. ∎
