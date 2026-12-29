# Extremal hitting times with a fixed number of edges

[Catalogue](../../README.md) · [Proof and prior work](PROOF.md) · [Maximum](MAXIMUM.md) · [Minimum](MINIMUM.md) · [Lean statements](../../lean/WalkAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

In a connected simple undirected graph $G$ on $n$ vertices and $m=n-1+k$ edges, a walk moves at each step to a uniformly chosen neighbor. Let $H(x,y)$ be its expected first visit time to $y$ starting at $x$, with $H(y,y)=0$. We study
$$
\varphi(G)=\max_{x,y\in V(G)} H(x,y).
$$
Zhu and Yang attribute [Question 1.1](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=2) to Zhu and Zhang. Their [Conjecture 5.5 in §6](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=8) proposes the two extremal shapes for large graphs.

## The largest value at every order and size

The complete graph has $\varphi=n-1$, including $n=1$. Otherwise choose the unique integers
$$
k=\binom{t-1}{2}+r-1,\qquad 1\le r<t,\qquad \ell=n-t-1.
$$
Then $\ell\ge0$, $m=\binom t2+r+\ell$, and
$$
\boxed{\max_G \varphi(G)=\ell(2m-\ell)+1+\frac{t^2-1}{r}.}
$$
Take a clique of size $t$, add a vertex $v$ adjacent to exactly $r$ clique vertices, and attach a path of $\ell$ edges at $v$. Start at any clique vertex missing $v$, and target the far end of the path, which is $v$ if $\ell=0$. This describes every graph and ordered pair attaining the maximum.

The [proof](MAXIMUM.md) uses the leaf identity, replacement of an edge at the target and the clique-neighborhood argument of [Brightwell and Winkler, Lemmas 2–4](https://math.dartmouth.edu/~pw/papers/maxhit.pdf#page=6). Their optimization allows the number of edges to vary. At fixed size we control the final two distance layers by counting missing edges. This forces a maximizing target to be a leaf until the remaining order is $t+1$.

## The smallest value for fixed positive cycle rank

For $k\ge1$ and $n\ge\max\{8k-7,5k+6\}$,
$$
\boxed{\min_G\varphi(G)=2m+1=2n+2k-1.}
$$
Equality holds precisely for a star with $k$ pairwise disjoint edges added among its leaves. Its worst ordered pairs start at a matching endpoint and end at an unmatched leaf. The [proof](MINIMUM.md) first forces a leaf and then uses that leaf as a target. This proves the common lower assertion of both parts of the conjecture for each fixed positive $k$ and all sufficiently large $n$.

## When the cycle rank grows

There is a sharp change at $16m=21n$. Suppose $m\ge12\,000\,000$ and $k\ge1$. If $16m<21n$, the same matched star is the unique minimizer up to isomorphism. At equality, **every** graph beating $2m+1$ comes from a connected simple $7$-regular graph by inserting two new vertices into each edge. The [finite argument](FINITE.md) also bounds the cost of short cycles.

Write $n=8N$ and $2m=21N$ at this boundary. A [finite test](CERTIFICATE.md) on one $7$-regular graph gives bounds for the minimum and a restriction on all minimizers. The [asymptotic construction](LOGERROR.md) gives
$$
\min_G\varphi(G)=\frac{104}{5}N+O(\log N)
$$
as $N$ tends to infinity through even integers. Thus the matched star eventually loses at the boundary. The minimum at arbitrary order and size remains open.

## Which degree enters the conjecture?

For $r=1$ the maximum is $t-1+(n-t)(n+t^2-2t)$, as in part (1). In [Case 2 and part (2)](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=9) the size equation uses the degree of $v$ in the core, $d(v)=r$. The displayed upper expression is
$$
1+\frac{t^2-1}{d(v)-1}+\ell(n+2d(v)+t^2-2t-3).
$$
Substituting $r+1$ here gives our value. When $\ell\ge1$, this is the degree of $v$ in the full graph. The size equation still needs $r$. The formula above for the maximum also covers $\ell=0$ and $r=t-1$.

Using $r$ in both places fails for $t=4$, $r=2$, $k=4$, and every $\ell\ge4$. On the proposed graph the actual time is $17/2+\ell(\ell+16)$, exceeding $16+\ell(\ell+14)$ by $2\ell-15/2$. The graph itself is extremal, in keeping with the tetracyclic prediction in §6, Figure 10. This discrepancy concerns the numerical expression.

## Verification

The [network model](../../lean/WalkNetwork.lean) uses a finite vertex set and symmetric loopless neighbor sets. The mass of a vertex set is twice its induced edge count. Connectivity means that every nonempty vertex set missing the target has an edge leaving it, for each target. The [mean](../../lean/WalkMean.lean) is the supremum of the finite sums of survival probabilities. The survival probabilities are defined recursively by uniform averaging, with survival at time zero precisely when the starting vertex differs from the target. This is the tail-sum convention for the expectation of a nonnegative integer-valued time.

The [first-step system](../../lean/WalkSystem.lean) has a unique solution on the vertex set. Truncation and comparison identify it with the mean. The formalization uses these finite recursions directly and does not construct an infinite path probability space. The main statements in [WalkAnswer](../../lean/WalkAnswer.lean) include the pairwise equality condition, the maximum and minimum over graphs at a given size, and the counterexamples. The inequalities hold for arbitrary vertex types with decidable equality. The sets of achievable values use natural-number labels.

[WalkThreshold](../../lean/WalkThreshold.lean) proves the exact minimum below the density threshold, including the equality cases. [WalkBoundary](../../lean/WalkBoundary.lean) proves the lower bound at equality and shows that graphs beating the star must be three-edge subdivisions, with a bound on every cyclic nonbacktracking walk in the underlying graph. [WalkTransition](../../lean/WalkTransition.lean) combines these results with the finite test. It assumes a comparison graph satisfying the stated mixing inequalities. The example with 226 vertices in the underlying graph is checked separately in Python. The existence argument for the asymptotic upper bound and the resulting logarithmic error estimate are written proofs.

From the repository root, run

```sh
(cd lean && lake env python3 -B check.py WalkAnswer WalkBoundary WalkTransition)
python3 -IB results/hitting-time-extrema/verify.py
python3 -IB results/hitting-time-extrema/check_sharp.py
python3 -IB results/hitting-time-extrema/check_certificate.py
```

All three Python checks also run with `-IBO` and require Python 3.10 or later. `check_certificate.py` checks the comparison graph and the transfer identities on small examples. `check_sharp.py` verifies the supplementary arithmetic. `verify.py` builds all 142 connected unlabeled graphs of orders two through six, solves the equations over the rationals and checks all 3,866 ordered pairs of distinct vertices against the maximum and equality description. It also checks the cyclic graphs with leaves, 84 examples for the maximum, four threshold cases for the minimum and four tests of the degree convention, including a negative control at $\ell=3$.
