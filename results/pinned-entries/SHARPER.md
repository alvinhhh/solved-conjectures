# At least a quarter minus two, uniformly

**Theorem.** For every even $n\ge44$ there exists a Latin square of order $n$ with a transversal and at least $\lfloor n/4\rfloor-2$ entries common to all transversals. In particular, the number is at least $\lceil n/5\rceil$ for all even $n\ge48$. For $n\equiv4$ or $10\pmod{24}$ the construction gives at least $\lfloor n/4\rfloor-1$ whenever $n\ge28$.

This strengthens [UNIVERSAL.md](UNIVERSAL.md) by replacing the short intervals. We use its displacement test, its long band with exactly the same $m,n,e$, its width-3 band and its two local permutations for the final intervals. All the definitions and checks for the long band there apply for any $m\ge7$ with $m\equiv1\pmod6$, $n$ even, $n\ge4m$ and $e=\mathbf 1_{3\mid n}$. In particular the long band does not require any other relation between $m$ and $n$.

## Parameters

Write $n=2N$. Take the unique pair $(w,b)$ with $d=w+3b\equiv N-2\pmod {12}$ from the table.

| $w$ | Allowed $b$ | $d$ |
|---:|---|---|
| 0 | 0, 1, 2, 3 | 0, 3, 6, 9 |
| 8 | 0, 1 | 8, 11 |
| 10 | 0, 1 | 10, 13 |
| 14 | 0, 1 | 14, 17 |
| 16 | 0, 1 | 16, 19 |

The twelve $d$ values cover the residues modulo 12 once each. Put $2m=N-d$. Since $N\ge22$ and $d\le19$, $2m\ge3$ and $2m\equiv2\pmod {12}$ imply $m\ge7$. Also $n=4m+6b+2w\equiv 1+2w\pmod3$, so $e=1$ precisely for widths 10 and 16.

## Intervals

Use $b$ initial width-3 intervals exactly as in [UNIVERSAL.md](UNIVERSAL.md). Put $p=3b$ and $q=p+2m=N-w$. For the remaining rows and columns use the A base $p$ and B base $N+p$. Put the long band at A origins $(m,m)$ as before. Use these same choices from the final intervals of the preceding proof.

* A rows $0,\ldots,m-1$ use $1,\ldots,m-1,0$.
* A rows $m+i$ for $0\le i<m$ use $m+X_i$.
* B rows $1,\ldots,2m-1$ use the same permutation defined there using $g$.

The first two parts together use exactly A columns $0,\ldots,2m-1$. We have deferred just the last long-band row. Thus the actual symbols from all choices so far, including the initial intervals, are precisely $1,\ldots,2q-1$ modulo $n$. The deferred row is the global row $q$ and we choose column $q+e$, which attains its maximum and gives symbol $2q+e$. For $w=0$ choose $q$ there, finishing the transversal.

For $w>0$ use A indices $0,\ldots,w$ at new base $q$, and B indices $0,\ldots,w-1$ at new base $N+q$. This partitions the remaining rows and columns, with A row zero the deferred row. Put one short band in A with local row origin $u=w-k+1$ and column origin $v$ given below. It has height $k$ and $u>0$, so the long and short bands are disjoint.

## Short tables

Each digit row has a prefix followed immediately by repetitions of its displayed period, truncated at length $n$. For width 10 the period here starts at relative index 5, so its pairs are reversed from the absolute-parity convention of [UNIVERSAL.md](UNIVERSAL.md).

```
w=8,  k=5, u=4, v=3          w=10, k=6, u=5, v=5
 30011 201                     01300 20
 01130 012                     12252 04
 24202 330                     20111 11
 13344 144                     45023 42
 42423 423                     34534 53
                               53445 35

w=14, k=8, u=7, v=6          w=16, k=9, u=8, v=8
 30020111 201                  30020120 120
 01202030 012                  01203001 201
 24113302 330                  24112233 033
 13451244 144                  13451414 414
 52536425 525                  52534642 552
 66364753 663                  66366375 366
 47747577 477                  47845757 747
 75675666 756                  85788586 885
                               78677868 678
```

Use the following lists of local columns in increasing local row order.

```
 8 A   0 5 1 2 3 6 4 7 8
   B   1 3 0 4 5 6 2 7
10 A   1 2 0 3 4 7 8 5 6 10 9
   B   0 4 2 6 7 9 1 3 5 8
14 A   0 1 3 4 8 5 2 6 12 7 9 10 11 13 14
   B   3 0 2 6 7 1 8 10 5 11 9 4 12 13
16 A   1 2 3 4 0 5 6 7 8 12 9 11 13 14 10 16 15
   B   0 1 13 5 2 6 3 9 10 4 7 11 8 12 14 15
```

These finite tables have the following checks. Use length $l=2w+16$, which has the required residue modulo 3, is even and is at most $n$. All longer admissible lengths add whole periods. The periodic part already contains every phase of a window of length $k$ and both joins with the prefix, so the Latin checks at $l$ apply for all these lengths, as in the preceding proof.

```
check each digit column permutes 0,...,k-1
check x -> x+B[i][x] permutes the residues modulo l for every i
check sum of (max(B[i])-i) is w and sum of (min(B[i])-i) is 1-w
check exactly w/2-1 rows have a unique maximum
check A and B permute their intervals, and A[0] = e
H = [j+A[j] for j=0,...,u-1]
for i=0,...,k-1:
    c = A[u+i]
    check c >= v and B_digit[i][c-v] = max(B_digit[i])
    append u+c+max(B_digit[i]) to H
append j+B[j] for j=0,...,w-1 to H
check sorted(H) = [0,...,2w]
```

Here $B_{\rm digit}$ denotes the band digits, as distinct from the B interval's column list. The checks hold by substitution and are implemented in `patchcheck` in [sharper.py](sharper.py). In $H$ the term for the deferred row is $e$, correct because its maximum displacement is zero. Twice either new base is $2q$ modulo $n$. Thus $H$ completes the symbols from $2q$ through $2N$ modulo $n$, proving the transversal claim.

## Count

The sum of row maxima is $2m+3b+w=N$. The sum of minima is $-N+1+\mathbf 1_{w>0}>-N$. Hence every transversal takes a maximum in every row. The guaranteed pin count is
$$
P=m-1+b+\begin{cases}0&w=0,\\ w/2-1&w>0.\end{cases}
$$
Since $\lfloor n/4\rfloor=m+\lfloor3b/2\rfloor+w/2$, the deficit is exactly $1+\lfloor b/2\rfloor+\mathbf 1_{w>0}$, at most 2 by the parameter table. It is 1 for the two listed residue classes, where the same argument applies starting at $m=7$. Finally, for multiples of four the bound implies $n/5$ when $n\ge40$, and for even orders congruent to 2 modulo 4 it implies $n/5$ when $n\ge50$. This proves the stated uniform threshold of 48. ∎
