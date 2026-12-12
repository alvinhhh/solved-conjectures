# A path of least period 8 and an attachment of least period 16

[Question and sources](README.md) · [Lean proof](../../lean/Periods.lean) · [Independent check](verify.py) · [Interval theorem](INTERVAL.md)

## Counterexample

Play connected subtraction with $L=\{1,4,5\}$. A move removes a connected set of $d\in L$ vertices whose removal leaves a connected graph or the empty graph. Write $g$ for the normal-play Grundy value, the least nonnegative integer absent from the set of values of legal successors. Write $\operatorname{mex}$ for this operation. In particular $g(\varnothing)=0$.

Take the path $P_9$ on nine vertices, rooted at its middle vertex $u$. For each $k\ge0$ join $u$ to one end of a path on $k$ new vertices, doing nothing for $k=0$. Denote the resulting tree by $T_k$. The two sequences, starting at index zero, are

| Sequence | Repeated word | Least eventual period |
| --- | --- | --- |
| $g(P_n)$ | `01012323` | 8 |
| $g(T_k)$ | `1012023013123204` | 16 |

In particular $g(T_{16t+1})=0$ and $g(T_{16t+9})=3$ for every $t\ge0$. No choice of a preperiod makes 8 a period of the second sequence.

## All legal moves

Write $p(n)=g(P_n)$. A legal move on a path takes an end segment, possibly the entire path. Thus

$$
p(n)=\operatorname{mex}\{p(n-d):d\in L,\ d\le n\}.
$$

Let $F(i,j,k)$ be the value of a center with three paths of $i,j,k$ further vertices attached to it. An arm of length zero contributes nothing. In particular $g(T_k)=F(4,4,k)$. Set $N=1+i+j+k$ and $M=\max(i,j,k)$.

* A removed set avoiding the center lies on one arm, since it is connected. It has to be a suffix of that arm, since the survivor is connected and contains the center. Every shortening of one arm by $d\in L$ that fits is legal.
* A removed set containing the center leaves either nothing or a suffix of one arm. For a given $d\in L$ this is possible exactly when $0\le N-d\le M$. Indeed we can retain the last $N-d$ vertices on a longest arm. The removed part contains the center and prefixes of all arms, hence is connected. The resulting option value is $p(N-d)$.

These are all options, including when one or more arms are empty. Their mex determines $F$ by induction on $N$.

## A finite certificate for the infinite sequences

Use the proposed word above for $p$ and these proposed words for $F$. Read each row from left to right starting at $k=0$, repeating it indefinitely. Interchange $i,j$ if necessary.

| $(i,j)$ | Word | $(i,j)$ | Word | $(i,j)$ | Word |
| --- | --- | --- | --- | --- | --- |
| $(0,0)$ | `1012323010123230` | $(1,1)$ | `1232301012323010` | $(2,3)$ | `2301012323010123` |
| $(0,1)$ | `0123230101232301` | $(1,2)$ | `2323010123230101` | $(2,4)$ | `3010123230101232` |
| $(0,2)$ | `1232301012323010` | $(1,3)$ | `3230101232301012` | $(3,3)$ | `3010123230101232` |
| $(0,3)$ | `2323010123230101` | $(1,4)$ | `2301012323010123` | $(3,4)$ | `0101232301012323` |
| $(0,4)$ | `3230101232301012` | $(2,2)$ | `3210103232101032` | $(4,4)$ | `1012023013123204` |

The following finite check verifies the recurrence. Each lookup uses a proposed word, with index reduced modulo its length.

```text
for n = 0,...,12:
    check p(n) = mex({p(n-d) for d in L with d ≤ n})
for i,j = 0,...,4 independently:
    for k = 0,...,20:
        N = 1+i+j+k
        S = empty set
        for d in {1,4,5}:
            if i ≥ d: put F(i-d,j,k) in S
            if j ≥ d: put F(i,j-d,k) in S
            if k ≥ d: put F(i,j,k-d) in S
            if 0 ≤ N-d ≤ max(i,j,k): put p(N-d) in S
        check F(i,j,k) = mex(S)
```

For example at $(4,4,15)$ the fixed arms supply 3 and 2. Shortening the variable arm gives 0, 2 and 1. No center move fits, so the mex is 4. All 13 path checks and all 525 star checks are proved by kernel reduction in [`p_small` and `small`](../../lean/Periods.lean). The [Python check](verify.py) also computes the values directly by cutting edges of explicit trees.

**Why the check suffices.** At $n\ge5$ every path move fits. Increasing $n$ by 8 preserves the proposed option values and answer. So the range $5\le n\le12$ checks all residues in this regime. At $k\ge5$, all variable-arm moves fit and $M=k$. A move through the center then fits exactly when $1+i+j\le d$, independent of $k$. Every option and the proposed answer repeat under $k\mapsto k+16$ since $8$ divides $16$. The range $5\le k\le20$ covers all residues, and the smaller $k$ were checked separately. Shortening a fixed arm keeps both fixed lengths in the table. The proposed values therefore obey every recurrence. Induction gives the actual Grundy values for all indices.

## Minimality

An eventual period $d$ of a word repeating from index zero is a period from zero. Translate any index and its shift by $d$ together by a sufficiently large multiple of the known period.

In the cyclic path word the change from a digit below 2 to a digit at least 2 occurs only on entry to residue 4 modulo 8. A period must preserve that transition, hence be divisible by 8. In the attachment word the digit 4 occurs only at residue 15 modulo 16, so a period must be divisible by 16. The displayed words attain these periods. This disproves the proposed equality.
