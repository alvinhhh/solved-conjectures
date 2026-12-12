# A proof of Knapp’s interval greedoid conjecture

[Question and sources](README.md) · [Lean theorem](../../lean/KnappAnswer.lean)

Knapp’s Conjecture 4.3.4 concerns the Tutte polynomial of a finite interval greedoid and the convolution

$$
C_G(x,y)=\sum_{A\subseteq E}T_{G|A}(0,y)T_{G/A}(x,0).
$$

We prove the following stronger statement.

**Theorem.** A finite interval greedoid $G$ is a matroid if

$$
C_G(x,1)=T_G(x,1)
$$

as polynomials in $x$. Consequently, the bivariate identity $C_G(x,y)=T_G(x,y)$ forces $G$ to be a matroid, as conjectured by Knapp.

The converse for matroids follows from the [Kook–Reiner–Stanton theorem](https://arxiv.org/abs/math/9712232). Here we prove the implication toward matroids. The hypothesis keeps $x$ as an indeterminate throughout.

## 1. Definitions and contraction

A finite greedoid $G=(E,\mathcal F)$ has $\varnothing\in\mathcal F$ and satisfies the following augmentation axiom. If $X,Y\in\mathcal F$ and $|X|>|Y|$, then $Y\cup\{e\}\in\mathcal F$ for some $e\in X\setminus Y$. Its rank function and total rank are

$$
\rho(A)=\max\{|X|:X\subseteq A,\ X\in\mathcal F\},
\qquad r=\rho(E).
$$

A basis of $A$ is a feasible subset of $A$ of size $\rho(A)$. Augmentation extends every feasible subset of $A$ to a basis of $A$. In particular, every feasible set has an ordering whose prefixes are feasible.

The interval axiom requires that, for feasible $X\subseteq Y\subseteq Z$ and $e\notin Z$, feasibility of both $X\cup\{e\}$ and $Z\cup\{e\}$ implies feasibility of $Y\cup\{e\}$.

A matroid is a greedoid whose feasible sets are closed under taking subsets. Its feasible sets are called independent. A loop belongs to no feasible set.

The restriction $G|A$ has feasible sets $\mathcal F\cap 2^A$. To define $G/A$, choose a basis $B$ of $A$. The feasible sets of $G/A$ are

$$
\{X\subseteq E\setminus A:B\cup X\in\mathcal F\}.
$$

This is Knapp’s contraction convention, including when $A$ is not feasible. Knapp proves independence of the chosen basis in [Proposition 1.3.11](https://bura.brunel.ac.uk/bitstream/2438/15891/1/FulltextThesis.pdf#page=19). The argument below works for every choice directly. Augmentation and the interval axiom pass to this family by adjoining $B$ before applying the relevant axiom. For $V\subseteq E\setminus A$, augmentation also gives

$$
\rho_{G/A}(V)=\rho(B\cup V)-|B|,
\qquad
\rho(G/A)\le r-\rho(A).
\tag{1}
$$

Indeed, extend $B$ to a basis of $B\cup V$ for the first equality. For the inequality, every feasible set of $G/A$ adjoins to $B$ to give a feasible set of $G$.

The Tutte polynomial is

$$
T_G(x,y)=\sum_{A\subseteq E}
(x-1)^{r-\rho(A)}(y-1)^{|A|-\rho(A)}.
$$

Put $t=x-1$. At $y=1$, only feasible sets contribute, so

$$
T_G(t+1,1)=\sum_{X\in\mathcal F}t^{r-|X|}.
\tag{2}
$$

## 2. The highest coefficient

Let

$$
S=\{e\in E:\{e\}\in\mathcal F\},
\qquad N=E\setminus S.
$$

Elements of $N$ may occur in larger feasible sets. Since every nonempty feasible set contains a feasible singleton, $\rho(A)=0$ precisely when $A\subseteq N$.

Equation (2) gives $[t^r]T_G(t+1,1)=1$. By (1), a summand of $C_G(t+1,1)$ can contribute to $t^r$ only if $A\subseteq N$. Such a contraction is deletion of $A$. If its rank is $r$, its leading coefficient at second argument $0$ is

$$
\sum_{V\subseteq N\setminus A}(-1)^{|V|},
$$

which vanishes unless $A=N$. The restriction factor is then $T_{G|N}(0,1)=1$. Thus

$$
[t^r]C_G(t+1,1)=
\begin{cases}
1,&\rho(S)=r,\\
0,&\rho(S)<r.
\end{cases}
\tag{3}
$$

The asserted polynomial identity therefore forces $\rho(S)=r$. We assume this from now on.

## 3. The singleton matroid and the first rank increase

The restriction $M=G|S$ is a matroid. To prove heredity, induct on the size of a feasible set $X\subseteq S$. Choose $e\in X$ with $X\setminus\{e\}$ feasible. Every subset $Y$ of $X\setminus\{e\}$ is feasible by induction. Apply the interval axiom to

$$
\varnothing\subseteq Y\subseteq X\setminus\{e\}.
$$

Since $\{e\}$ and $X$ are feasible, so is $Y\cup\{e\}$. This proves heredity. Augmentation is inherited. The matroid $M$ is loopless and has rank $r$.

Define $\operatorname{cl}_M(U)=\{s\in S:\rho_M(U\cup\{s\})=\rho_M(U)\}$. A flat is a set equal to its closure. If $B$ is a basis of $U$, augmentation shows that

$$
\operatorname{cl}_M(U)=\operatorname{cl}_M(B),
\qquad
\rho_M(\operatorname{cl}_M(U))=|B|.
$$

For completeness, an element augments $B$ exactly when adjoining it raises the rank of $U$. Also, a feasible set larger than $B$ inside $\operatorname{cl}_M(B)$ would augment $B$ by an element that, by definition, cannot augment it. These observations give both assertions and show that closure is a flat.

We need a corresponding rank equality in $G$. If $F$ is an $M$-flat and $B$ is a basis of $F$, then, for every $V\subseteq E$,

$$
\rho(B\cup V)=\rho(F\cup V).
\tag{4}
$$

To see this, augment $B$ to a basis of $F\cup V$. No augmentation can add an element $s\in F\setminus B$. Indeed, if a feasible intermediate set $H\supseteq B$ admitted $s$, the interval axiom applied to $\varnothing\subseteq B\subseteq H$ would make $B\cup\{s\}$ feasible, contradicting that $B$ is a basis of $F$. All added elements therefore lie in $V$, proving (4). In particular, if $B$ is a basis of $U\subseteq S$, then

$$
\rho(B\cup V)=\rho(U\cup V)
=\rho(\operatorname{cl}_M(U)\cup V).
\tag{5}
$$

Define

$$
Q(U)=\{e\in N:B\cup\{e\}\in\mathcal F\},
$$

where $B$ is any $M$-basis of $U$. Equation (5) shows that this depends only on the flat $\operatorname{cl}_M(U)$. Write $Q_F$ for its value on a flat $F$, and $q_F=|Q_F|$.

For $U\subseteq S$ and $J\subseteq N$, we have the exact criterion

$$
\rho(U\cup J)>\rho_M(U)
\quad\Longleftrightarrow\quad
J\cap Q(U)\ne\varnothing.
\tag{6}
$$

For the forward implication, augment a basis $B$ of $U$ using a larger feasible subset of $U\cup J$. An element of $U\setminus B$ cannot augment $B$, so the augmenting element belongs to $J\cap Q(U)$. The reverse implication follows from the definition of $Q(U)$.

Suppose $G$ is not a matroid. Some feasible set must then meet $N$, since otherwise its feasible sets would be exactly those of $M$ with $N$ added as loops. Apply (6) to the $S$ and $N$ parts of this feasible set. Its total size exceeds the rank of its $S$ part, so some $Q_F$ is nonempty. Let

$$
k=\min\{\rho_M(F):F\text{ an }M\text{-flat},\ Q_F\ne\varnothing\}.
\tag{7}
$$

We have $1\le k\le r-1$, since no element of $N$ augments the empty set and no element augments a rank-$r$ basis. Moreover, every feasible set meeting $N$ has size at least $k+1$, by (6). Thus the coefficient of $t^{r-k}$ in (2) is the number of independent $k$-subsets of $M$.

## 4. A coefficient calculation by subset inversion

We calculate $[t^{r-k}]C_G(t+1,1)$.

By (1), terms with $\rho(A)\ge k+1$ have degree at most $r-k-1$ and can be discarded. In every remaining term write $A=W\cup I$, where $W\subseteq S$, $I\subseteq N$, and $a=\rho_M(W)$. No feasible subset of $A$ meets $N$, so $\rho(A)=a$ and

$$
T_{G|A}(0,1)=
\sum_{\substack{D\subseteq W\\D\text{ independent in }M}}
(-1)^{a-|D|}.
\tag{8}
$$

The chosen contraction basis $B$ of $A$ is therefore a basis of $W$. Extend $B$ to an $M$-basis of $S$. This extension uses no element of $W\setminus B$, since all those elements lie in $\operatorname{cl}_M(B)$. It therefore survives deletion of $A\setminus B$. Together with (1), this proves

$$
\rho(G/A)=r-a.
\tag{9}
$$

For a subset $V\subseteq E\setminus A$, put

$$
V=(U\setminus W)\cup J,
\qquad W\subseteq U\subseteq S,
\quad J\subseteq N\setminus I.
$$

Equations (1) and (5) give

$$
\rho_{G/A}(V)=\rho(U\cup J)-a.
\tag{10}
$$

Its exponent of $t$ in the quotient polynomial is therefore $r-\rho(U\cup J)$. By (6) and the minimality of $k$, this exponent equals $r-k$ exactly when

$$
\rho_M(U)=k,
\qquad J\cap Q(U)=\varnothing.
\tag{11}
$$

Fix such a set $U$, write $Q=Q(U)$ and $q=|Q|$, and sum over $W\subseteq U$. If $\rho_M(W)<k$, then $Q(W)=\varnothing$ by (7), so $I$ is unrestricted by (6). If $\rho_M(W)=k$, then $W$ and $U$ have the same closure, and the condition $\rho(A)=a$ is exactly $I\cap Q=\varnothing$.

Set

$$
H_k(W)=
\sum_{\substack{D\subseteq W\\D\text{ independent in }M}}
(-1)^{k-|D|}.
$$

At the target exponent, the quotient term has sign
$(-1)^{|U\setminus W|+|J|-k+a}$. Multiplying by (8) gives

$$
(-1)^{|U\setminus W|+|J|}H_k(W).
\tag{12}
$$

For fixed $I$, the inner sum over $J$ is

$$
\sum_{J\subseteq N\setminus(I\cup Q)}(-1)^{|J|}
=
\begin{cases}
1,&N\setminus Q\subseteq I,\\
0,&\text{otherwise}.
\end{cases}
$$

Consequently, summing over $I$ and $J$ multiplies (12), without its $J$ sign, by $2^q$ when $\rho_M(W)<k$, and by $1$ when $\rho_M(W)=k$. In the latter case the sole surviving choice is $I=N\setminus Q$.

Subset Möbius inversion gives

$$
\begin{aligned}
\sum_{W\subseteq U}(-1)^{|U\setminus W|}H_k(W)
&=
\sum_{\substack{D\subseteq U\\D\text{ independent}}}
(-1)^{k-|D|}
\sum_{D\subseteq W\subseteq U}(-1)^{|U\setminus W|}\\
&=\mathbf 1_{\{U\text{ independent}\}}.
\end{aligned}
\tag{13}
$$

The inner sum vanishes unless $D=U$. If this happens, $U$ is independent and its size is $\rho_M(U)=k$, so its sign is $1$.

Write

$$
P_k(U)=\sum_{\substack{W\subseteq U\\\rho_M(W)=k}}
(-1)^{|U\setminus W|}H_k(W).
$$

The contribution of the fixed set $U$ to the desired coefficient is therefore

$$
\mathbf 1_{\{U\text{ independent}\}}
+(2^q-1)
\left(\mathbf 1_{\{U\text{ independent}\}}-P_k(U)\right).
\tag{14}
$$

Group the correction in (14) by the flat $F=\operatorname{cl}_M(U)$. Let $K=M|F$, and let $b(K)$ denote its number of bases. The indicators sum to $b(K)$. The other terms satisfy

$$
\begin{aligned}
\sum_{\substack{U\subseteq F\\\rho_M(U)=k}}P_k(U)
&=
\sum_{\substack{W\subseteq F\\\rho_M(W)=k}}
H_k(W)
\sum_{W\subseteq U\subseteq F}(-1)^{|U\setminus W|}\\
&=H_k(F)=T_K(0,1).
\end{aligned}
\tag{15}
$$

Every superset of a spanning $W$ inside $F$ still spans $F$, so the inner sum is unrestricted and vanishes unless $W=F$.

Let $D_G=C_G-T_G$. Subtracting the contribution from (2) gives

$$
\boxed{
[t^{r-k}]D_G(t+1,1)
=\sum_{\substack{F\text{ an }M\text{-flat}\\\rho_M(F)=k}}
(2^{q_F}-1)\bigl(b(M|F)-T_{M|F}(0,1)\bigr).
}
\tag{16}
$$

## 5. The coefficient is strictly positive

We prove the needed inequality directly from independent sets.

**Lemma.** For every finite matroid $K$,

$$
\Delta(K):=b(K)-T_K(0,1)\ge0,
$$

with strict inequality whenever $\rho(K)>0$.

**Proof.** Induct on the ground-set size. If $K$ has rank zero, its only independent set and only basis are empty, so $\Delta(K)=0$. Deleting a loop changes neither quantity, so induction applies. A coloop is an element contained in every basis. If $e$ is a coloop, every independent set avoiding $e$ can be extended to a basis containing $e$, and hence remains independent after adjoining $e$. Pairing these sets with their extensions cancels the signed sum

$$
T_K(0,1)=\sum_{D\text{ independent}}(-1)^{\rho(K)-|D|}.
$$

Thus $T_K(0,1)=0$ and $\Delta(K)=b(K)>0$.

Otherwise choose a nonloop $e$, which is not a coloop. Deletion has the same rank as $K$. Define $K/e$ by declaring $J$ independent when $J\cup\{e\}$ is independent in $K$. Heredity and augmentation follow immediately from those of $K$, and its rank is $\rho(K)-1$. Splitting independent sets according to whether they contain $e$ gives

$$
T_K(0,1)=T_{K\setminus e}(0,1)+T_{K/e}(0,1).
$$

Splitting bases in the same way gives

$$
b(K)=b(K\setminus e)+b(K/e).
$$

Hence $\Delta(K)=\Delta(K\setminus e)+\Delta(K/e)$. By induction, the first term is strictly positive because deletion retains positive rank, and the second is nonnegative. This proves the lemma. $\square$

Every matroid $M|F$ in (16) has positive rank $k$. Every factor $2^{q_F}-1$ is nonnegative, and at least one is positive by the definition of $k$. The lemma therefore makes (16) strictly positive. This contradicts $C_G(x,1)=T_G(x,1)$ and proves the theorem. $\square$
