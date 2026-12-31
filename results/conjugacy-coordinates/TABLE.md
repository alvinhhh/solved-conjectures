# Optimal finite-table tests

Let a semigroup of order $n$ be specified by a random-access multiplication table. Assume associativity and word-sized indices.

**Theorem.** Each of the tests
$$
        {\sim_c}\cap{\sim_p^*}=\Delta,\qquad
        {\sim_c}\cap{\sim_{tr}}=\Delta
$$
takes $O(n^2)$ time and space. On failure one can produce an offending pair with witnesses in the same bounds. Each decision requires $\Omega(n^2)$ table queries in the deterministic worst case, even for aperiodic semigroups with zero.

## Upper bound

Use [the corner criteria](CORNERS.md). The [finite diagonal test for natural conjugacy](https://github.com/alvinhhh/solved-conjectures/blob/main/results/extreme-conjugacy/GREEN.md) deals with a related obstruction. Here the supports are determined by annihilators and we need two class labels.

Detect the zero and identity by scanning the table. Adjoin an identity if needed and work in $M=S^1$. For each $u\in M$ generate powers until reaching the idempotent $u^\omega$. The list before its first repetition contains this idempotent, so $|M|$ steps suffice per element. Record $u''=uu^\omega$.

1. Check all inverse pairs $u,v$. If $uv\ne vu$, return these two idempotents. For each $u$ having any mutual inverse, record just one inverse $v$. After the commutation test, $p=uv=vu$ is the identity of a subgroup containing $u$, so $p=u^\omega$ is independent of the choice. For this $u$ scan all $x\in M$ with $pxp=x$ and check $ux=xu$. If that fails, return $x,vxu$. The necessity proof of (U) gives c-witnesses and a primary step for both kinds of failure. A primary step also implies trace conjugacy. For the idempotents, $u,v$ are already trace witnesses. For $x$ and $y=vxu$, use $G=x^\omega u$ and $H=v x^\omega$. Conjugation in $pMp$ takes $x^\omega$ to $v x^\omega u=y^\omega$, giving $GH=x^\omega$, $HG=y^\omega$, $xG=Gy$ and $yH=Hx$.
2. Compute just $|L(a)|$ for every $a$. Since $L(a)\subseteq L(ap)$, comparing cardinalities suffices to test annihilator equality in constant time. For each $a\in S$ start at $1$ and scan all idempotents once. Replace the candidate by $p$ if $p\in I(a)$ and $p$ lies below it. When the least member of $I(a)$ is reached it is accepted and can never be displaced. Save $p_a$ and $a p_a$.
3. For primary closure construct the graph with undirected edges between $xy$ and $yx$ for $x,y\in S$. A traversal labels its components in quadratic time. For trace use $a''$ as labels. Test for repeated pairs of first and second labels by a two-dimensional array.

A collision gives a common $p=p_a=p_b$ serving as both c-witnesses, by the common-fibre proof. For primary closure retain the factors on the edges to read off a swap path. For trace $a''=b''$ gives $a^\omega=b^\omega$, and this common idempotent works as both trace witnesses.

## Primary lower bound

For $n\ge5$ take distinct elements $0,e,w$ and $n-3$ further letters. Make $0$ a zero and every product of two nonzero elements equal to $e$. The semigroup is commutative so the primary test succeeds. Change any single ordered entry $(i,j)$ for distinct further letters to $w$. Products of three nonzero elements still equal $e$ in both associations, and squares are unchanged. Now $ij=w$ and $ji=e$ are distinct and c-conjugate via $e$ in both directions. Hence the primary test fails. All $(n-3)(n-4)$ such entries must be read on the initial table.

## Trace lower bound

For $m\ge1$ take distinct symbols
$$
       0,\ e,\ z,\quad x_i,w_i\ (1\le i\le m),\quad y_j\ (1\le j\le m).
$$
Let $A$ be any Boolean $m$ by $m$ matrix. The only nonzero products are
$$
       e^2=e,\qquad ex_i=x_i e=ew_i=w_i e=w_i,\qquad
       y_jx_i=z\quad\text{if }A_{ji}=1.
$$
The nonzero triple products are precisely $eee$ and the words with two copies of $e$ and a single $x_i$ or $w_i$. Both associations give the same value. All elements except $e$ have square zero. The only regular elements of $M$ are $0,e,1$, since $ava=0$ for all other $a$ and all $v\in M$. Thus (U) holds.

For $w_i$ the least member of $I(w_i)$ is $e$. For $x_i$ the idempotent $e$ is eligible exactly when column $i$ has no ones. Indeed the only possible extra nonzero left multiples for $x_i$ compared with $x_i e=w_i$ arise from the $y_j$. The nonzero elements $z,y_j$ have only $1$ eligible. The first labels of $0,e$ are themselves. Consequently the only possible repeated first labels are those of $x_i,w_i$ for an all-zero column. Both group parts are then zero. The trace test succeeds exactly when **each column contains a one**.

Against a deterministic decision procedure, answer each new matrix query by zero until the last previously unread position of its column, where the answer is one. While any column remains unfinished, both a successful and a failing completion are possible. This forces $m^2$ queries. The order is $3m+3$. Up to two extra symbols annihilating everything can be added to attain each intermediate order. Each new symbol has only $1$ eligible and its own first label, leaving the test unchanged.
