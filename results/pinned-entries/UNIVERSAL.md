# Latin squares with a quarter of a transversal forced, up to a constant

**Theorem.** For every even $n\ge64$ there is a Latin square of order $n$ with a transversal and at least
$$
\left\lceil\frac n4-\frac92\right\rceil
$$
cells common to all transversals. This gives at least $\lceil n/5\rceil$ for every even $n\ge88$ (at 88 the two ceilings agree). For $n\equiv4\pmod{24}$ and $n\ge28$ the construction gives at least $n/4-1$.

All indices start at zero. The proof uses short words over small integers, a finite check of bounded size, and explicit permutations. The companion [universal.py](universal.py) implements the construction and checks.

## Parameters and counting

Write $n=2N$. Choose $a\in\{0,1,2\}$ congruent to $N-2$ modulo 3, and put $e=1$ if $3\mid n$, otherwise $e=0$. Thus $e=1$ exactly when $a=1$. Take the unique $b\in\{0,1,2,3\}$ such that
$$
N=10a+3b+2m+3e,\qquad m\equiv1\pmod6 .
$$
Indeed $N-10a-3e\equiv2\pmod3$, and subtracting $3b$ gives the four possible residues modulo 12 in this class. Choose residue 2. For $N\ge32$, we have $2m\ge32-29=3$ and $2m\equiv2\pmod{12}$, hence $m\ge7$. Everything below works whenever $m\ge7$, in particular when $a=b=e=0$ and $n=4m\ge28$.

We modify addition modulo $n$, writing $L(r,c)=r+c+D(r,c)\pmod n$ with integer displacements. In a band with row origin $o$, column origin $h$ and digit rows $B_i$ of length $n$, set
$$
L(o+i,c)=o+c+B_i[(c-h)\bmod n]\pmod n .
$$
The displacement is $B_i-i$. All bands have disjoint row sets and all remaining displacements are zero. A band of height $k$ preserves the Latin property if every digit column permutes $0,\ldots,k-1$ and each $x\mapsto x+B_i[x]$ permutes the residues modulo $n$.

Here are the contributions, justified below. Minima and maxima are summed over rows.

| Band | Multiplicity | Minimum sum | Maximum sum | Rows with unique maximum |
|---|---:|---:|---:|---:|
| Long | 1 | $1-2m$ | $2m$ | $m-1$ |
| Width 10 | $a$ | $-9$ | $10$ | 4 |
| Width 3 | $b+e$ | $-3$ | $3$ | 1 |

By the displacement observation of [Ghafari and Wanless](https://arxiv.org/pdf/2607.17547v2#page=6), summing over any transversal gives the congruence $\sum_T D\equiv-n(n-1)/2\equiv N\pmod n$. Our bounds are $-N+1+a$ and $N$, so every transversal takes a maximum in every row. Once a transversal is exhibited, the number of pinned cells is at least
$$
P=m-1+4a+b+e,\qquad \frac n4-P=1+a+\frac{b+e}{2}\le\frac92 .
$$
The last inequality uses $e=0$ when $a=2$.

## The long band

It has rows $0,\ldots,m$. Write $s=n\bmod3$. Form a length-$n$ word $F$ with the specified start and end, filling the middle with copies of $(-2,1,1)$.

| $s$ | Start | End |
|---:|---|---|
| 0 | $(2,-1,1)$ | $(-2,1,-1)$ |
| 1 | $(2,0)$ | $(-2,0)$ |
| 2 | $(2,0)$ | $(-2,1,-1)$ |

In rows $3\le i\le m-2$ set
$$
B_i[x]=i+F[(x-i+1)\bmod n].
$$

The remaining five rows are given in order $0,1,2,m-1,m$. Each line $A,U,C,V,E$ means concatenate $A$, then $(m-7)/3$ copies of $U$, then $C$, then exactly $n-m-5$ digits from the infinite repetition of $V$, then $E$. **Add $m-3$ to every digit in the last two rows.**

```
s      A    U   C      V   E
0      3001 120 201201 120 20
       0120 201 130020 201 12
       1413 033 023133 033 03
       3303 303 123303 303 30
       1231 231 231231 231 23

1      3001 201 201201 201 01
       0112 012 030012 012 12
       2420 330 312330 330 30
       0330 330 233033 033 33
       3123 123 122312 312 12

2      3001 201 201201 201 20
       0112 012 030012 012 12
       1420 330 312330 330 03
       3303 303 133033 033 30
       1231 231 222312 312 23
```

The digit minimum in row $i$ is $\max(0,i-2)$ and the maximum is $M_i=\min(m,\max(3,i+2))$. The following relative columns attain those maxima. They are unique except in the last two rows.
$$
(X_0,\ldots,X_m)=(0,m-2,1,2,\ldots,m-3,m-1,m+e).
$$
Subtracting $i$ gives maximum displacements $(3,2,\ldots,2,1,0)$ and minimum displacements $(0,-1,-2,\ldots,-2)$.

### Finite verification and why it suffices

Use the following finite checks, also implemented in the function `finite`.

```
for m in (7,13,19,25):
    for n in (4m,4m+2,4m+4):
        form F, B and X as above
        check both x -> x + F[x] and x -> x - F[x] permute Z/nZ
        for i in 0,...,m:
            check x -> x + B[i][x] permutes Z/nZ
            check the stated minimum, maximum, X[i] and uniqueness
        for x in 0,...,n-1:
            check sorted(B[i][x] for i in 0,...,m) equals [0,...,m]
```

These checks pass by direct substitution. To justify the reduction, every row word has range at most four, as does $F$. A collision for $x\mapsto x+W[x]$ would require $W[x]-W[(x+d)\bmod n]=d$ for some $1\le d\le4$, ordering the two positions by decreasing value. Apply this also to $W=-F$. Thus cyclic windows of length five suffice. Extending a periodic run of period three and length at least seven by multiples of three adds no new such window. It already contains all three phases, and both joins are preserved. This applies to $F$, the $V$ runs and the $U$ runs starting at $m=25$. The cases $m=7,13,19$ were checked separately. The same argument preserves the digit sets, and a digit seen only once cannot lie in a repeated run being extended, where each phase already occurs twice. The selected positions in the five boundary rows lie in $A$ or $C$ with fixed offsets. In the interior they use $F[0]$.

For columns, the interior digits are distinct because $y\mapsto y-F[y]$ is a permutation, with $y=x-i+1$ modulo $n$. They lie in $[0,m]$. For $m\ge13$ the first three rows have digits in $[0,4]$, and can meet only interior indices $3,\ldots,6$. The last two rows have digits in $[m-3,m]$, and can meet only interior indices $m-5,\ldots,m-2$. These two boundary digit ranges are disjoint.

Here are explicit details that reduce these remaining comparisons to the same finite cases. For $m\ge25$, keep the columns in
$$
[0,8],\quad [m-9,m+8],\quad [n-9,n-1].
$$
For fixed $s$, their compared digit tuples are independent of $m,n$ at fixed distance from $0,m,n$, respectively, after subtracting $m-3$ in the upper-index group. Indeed the arguments of $F$ in the first group are $x-2,\ldots,x-5$ modulo $n$, and in the second are $x-m+3,\ldots,x-m+6$ modulo $n$. Each argument is either a fixed distance from an end of $F$ or in its repeating middle in a fixed phase. The same holds for the five boundary words by the table. On the two gaps $[9,m-10]$ and $[m+9,n-10]$ all compared words are periodic with period three, with every phase present already at $m=25$. Hence no new column comparison arises. For each smaller checked $m$, keep $[0,m+8]$ and $[n-9,n-1]$ and use the same reasoning on $[m+9,n-10]$, of length at least three even at $m=7,n=28$. For $m=7$ simply compare all eight rows there. This proves the long-band claims at every required length.

## The short bands

For width 3 use the following digit strings, continuing to length $n$.
```
11 20 20 20 ...
20 11 11 11 ...
02 02 02 02 ...
```
For width 10 each row gives a five-digit prefix and then the pair indexed by $x\bmod2$ for $x\ge5$ (parity includes the prefix).
```
01300 02
12252 40
20111 11
45023 24
34534 35
53445 53
```
For both, check at length 20 that each digit column is a permutation and each $x\mapsto x+B_i[x]$ is a permutation. The maximum digit difference is five, and all cyclic windows of length six already occur at length 20. The two periods and their joins with the prefixes persist at all larger even lengths. The extrema give the short-band entries of the counting table directly. Relative columns $(2,0,1)$ or $(2,0,3)$ maximize the width-3 rows, and $(2,3,0,1,5,4)$ maximize the width-10 rows.

## A transversal

Use paired intervals with bases $p$ and $N+p$, denoted A and B. In either interval use the same base for rows and columns. A local row $i$ choosing local column $c$ gives symbol $2p+i+c+D\pmod n$, since $2N=n$. Whenever we specify a band locally, add the indicated base to both its origins.

### Initial intervals

Start at $p=0$. Take $a$ intervals of width 10 and $b$ of width 3 successively, increasing $p$ by the width $w$ after each. For each pair use A indices $0,\ldots,w-1$ and B indices $1,\ldots,w$. Put the corresponding short band in B with both local origins 5 for width 10 and 1 for width 3. The local column permutations in increasing row order and the resulting local symbol lists $i+c+D$ are

```
                 columns                       symbols
10 A    1 4 0 6 7 8 2 3 9 5           1 5 2 9 11 13 8 10 17 14
10 B    2 4 1 3 7 8 5 6 10 9          3 6 4 7 15 18 12 16 20 19
 3 A    1 2 0                         1 3 2
 3 B    3 1 2                         6 4 5
```
Thus each pair supplies the next $2w$ symbols after $2p$.

### Final intervals

Now $p=10a+3b$ and $N-p=2m+3e$. Use A indices $0,\ldots,2m+3e$ and B indices $1,\ldots,2m+3e-1$. Globally all A intervals partition $0,\ldots,N$ and all B intervals partition $N+1,\ldots,2N-1$.

In A put the long band with both local origins $m$. In rows $0,\ldots,m-1$ take columns $1,2,\ldots,m-1,0$. In rows $m+i$ take $m+X_i$. The first part supplies the odd symbols $1,3,\ldots,2m-3$ and the even symbol $m-1$. The band supplies the odd symbols $2m+3,2m+5,\ldots,4m-1$, the even symbol $3m+1$ and the symbol $4m+e$.

For B indices $1\le j\le2m-1$, put $t=(m-1)/2$, $Q=t+1$, $R=3t+2$. Use column $t+1$ at $j=R$, and $R$ at $j=t$. For $j=t+h$, $1\le h\le Q$, use column $t+g(h)$ where
$$
g(h)=\begin{cases}
h-2 & h\text{ even},\\
h+2 & h\text{ odd and }h+2\le Q,\\
2Q-1-h & h\text{ the largest odd number at most }Q .
\end{cases}
$$
Elsewhere use $j$ itself. The even and odd cases give $g(1),\ldots,g(Q)$ as a permutation of $0,2,3,\ldots,Q$. The sums $h+g(h)$ run through $2,4,\ldots,2Q-2$ and $2Q-1$. Thus these B columns permute $1,\ldots,2m-1$. Their symbols are all even numbers from 2 through $4m-2$ except $m-1$ and $3m+1$, together with $2m-1$ and $2m+1$. Indeed the two special rows give $2m+1,2m$, and the $g$ rows give $m+1,m+3,\ldots,2m-2$ and $2m-1$.

When $e=0$ this completes both permutations with all local symbols $1,\ldots,4m$. When $e=1$, A row $2m$ has used column $2m+1$ and supplied $4m+1$. Put a width-3 band in A with local origins $(2m+1,2m)$. In those last three A rows take columns $2m+(2,0,3)$, supplying $4m+(5,3,6)$. In B rows $j=2m,2m+1,2m+2$ take column $j$ in each row, supplying $4m+(0,2,4)$. This fills the remaining columns and completes $1,\ldots,4m+6$.

After adding $2p$ in each pair, the symbols exhaust $1,\ldots,2N$ modulo $n$. This gives a transversal and proves the theorem. ∎
