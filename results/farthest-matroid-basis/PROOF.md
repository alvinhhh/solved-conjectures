# A deterministic PTAS for Farthest Matroid Basis

[Problem and previous bounds, §§1.4 and 4](https://arxiv.org/pdf/2611.27934#page=9) · [Finite checks](verify.py)

**Theorem.** Let $M$ be a matroid on a ground set $E$ of size $n$, given by an independence oracle. Given $k\ge1$ bases $A_1,\ldots,A_k$ and $0<\varepsilon<1$, one can deterministically find a basis $B$ with
$$
\min_i |B\setminus A_i|\ \ge\ (1-\varepsilon)\max_{O\text{ basis}}\min_i|O\setminus A_i|
$$
in polynomial time for fixed $\varepsilon$. In particular no lower bound on the diameter is needed. We count oracle calls and ordinary bit operations apart from the cost of the calls.

Write $d(B,C)=|B\setminus C|=|B\triangle C|/2$. The source gives a randomized PTAS for large diameter and a randomized quasi-polynomial scheme in general. Its small-diameter algorithm lists all sets of edits from a fixed basis. Instead, we guess a **nearest** input basis to an optimum. In that coordinate system, we branch on batches of forced edits in short prefixes or find a distribution in which every other edit is rare. A rounding argument can then afford a union bound even when the optimum is small.

Set $b=\lceil1/\varepsilon\rceil$, $h=4b$ and $L=\lceil\lg(4k)\rceil$, with $\lg$ denoting logarithm to base two. Return the best basis seen, including $A_1$. It suffices to handle the case of a positive optimum $R$, which we may guess by trying $1,\ldots,n$. If a guess fails, no conclusion about feasibility is needed.

## 1. A rounding rule

Suppose $x$ is given as a rational convex combination of incidence vectors of bases. We use potentials built from linear functions and products. On lines parallel to a difference of unit vectors, a product
$$
\prod_{e\in T}(1+c\,p_e)
$$
is concave when all factors are nonnegative and either all $p_e=x_e$ or all $p_e=1-x_e$. Indeed, at most two factors vary. If both vary, their slopes are opposite. The same holds for sums with nonnegative weights and an added affine function. Only values in the unit cube are needed.

We can round to a basis without increasing such a potential. Take two bases of positive weights $\alpha,\beta$. If they differ, take an element $e$ of the first outside the second and find a reverse partner $f$ for which exchanging the two elements leaves both sets bases. This is the symmetric basis exchange property. For example, the fundamental circuit of $e$ in the second basis must contain some element other than $e$ outside the closure of the first basis minus $e$, since otherwise $e$ would lie in that closure. Test partners with the oracle.

Change just the first basis by this exchange or just the second by the reverse exchange. The original average is between the two resulting averages on an exchange line, so at least one choice does not increase the potential. Make that choice. Each step increases the intersection by one. Coalesce identical bases and repeat until one basis remains. Coordinates initially fixed to zero or one remain fixed. This is the elementary merge in [swap rounding](https://arxiv.org/abs/0909.4348), choosing by potential instead of randomization.

## 2. Large optimum

Here $R\ge h^2 L$. Put $\eta=1/h$ and $T=h^2 n L$. Begin with all constraint weights $w_i=1$. In each of $T$ rounds find a basis $B$ maximizing $\sum_i w_i d(B,A_i)$ by ordinary weighted matroid greedy. Update
$$
w_i\ \gets\ w_i(1-\eta d(B,A_i)/n).
$$
Each round the objective is at least $R\sum_i w_i$ by comparison with an optimum. The final weight sum is at most $k\exp(-\eta RT/n)$. With $x$ the average incidence vector and $\mu_i=\sum_{e\notin A_i}x_e$, each final weight is at least $(1-\eta)^{T\mu_i/n}$ by concavity of $\log$ on the line segment from $1$ to $1-\eta$. Using $-\log(1-\eta)\le\eta/(1-\eta)$, with $\log$ the natural logarithm here, gives
$$
\mu_i\ge(1-\eta)(R-n\log k/(\eta T))\ge(1-2\eta)R.
$$
Round using $a=\lfloor(1-4\eta)R\rfloor$ and the potential
$$
\sum_i (1-\eta)^{-a}\prod_{e\notin A_i}(1-\eta x_e).
$$
Each term is at most
$$
\exp\left(\frac{\eta(1-4\eta)R}{1-\eta}-\eta(1-2\eta)R\right)
\le\exp(-\eta^2 R).
$$
Thus the sum starts below one. At an integral point any distance at most $a$ would contribute at least one. This proves the guarantee in this regime.

## 3. Small optimum and a search with rare edits

Suppose $1\le R<h^2L$. Try each input basis as anchor $A$. Fix a branch of this outer enumeration on which some optimum $O$ has $d(O,A)=R$. A basis $B$ has edit set $X(B)=B\triangle A$. At a node we have forced a set $F$ of edits, initially empty. The available bases satisfy
$$
 F\subseteq X(B),\qquad d(B,A)=R.
$$
Their edit sets all have size $2R$. Discard empty nodes. A linear objective on edits can be minimized over the available bases by weighted matroid intersection. Delete $F\cap A$, contract $F\setminus A$ after checking independence, and use a partition matroid with capacities $r-R$ on the remaining elements of $A$ and $R-|F\setminus A|$ outside it, where $r$ is the rank. Require total size $r-|F\setminus A|$ and reject invalid capacities. This forces both capacities tight. An edit inside $A$ has the negative of the coefficient for selecting its element, up to an additive constant. A sufficiently large uniform cardinality bonus handles the requirement of full size.

Put
$$
t=\lfloor R/(2b)\rfloor+1,\quad
z=2\left\lceil (4k(n+1))^{1/t}\right\rceil,\quad q=48 b z .
$$
All roots used to choose integers can be rounded by integer comparisons.

On the ground set $E\setminus F$ start edit weights $w_e=1$, and write $W=\sum_e w_e$. If there are no remaining elements, use the unique available basis. Otherwise repeat the following at most $T'=q\lceil\lg(2n)\rceil$ times.

* Choose an available basis minimizing the weight of the remaining edits $X(B)\setminus F$.
* If that weight is greater than $W/q$, branch as below and end this node's rounds.
* Otherwise record the basis and double the weights of its remaining edits.

**Branching.** Order the remaining elements by nonincreasing weight. For each $j=1,\ldots,2R-|F|$, force in turn every $j$-subset of the first $\min(qj,n-|F|)$ elements, adding that subset to $F$ and recursing.

If $O$ was available, it survives in a child. Indeed the weight fraction of its remaining edits exceeds $1/q$. Some prefix of length $u$ therefore contains more than $u/q$ of these edits. To see this, write the nonincreasing weights as a nonnegative combination of initial-segment indicators by taking successive differences, using zero after the last weight. If that prefix has $j$ of the edits, then $u<qj$ and all $j$ can be forced together in one of the enumerated children.

**Finishing all rounds.** The final weight sum is at most $n(1+1/q)^{T'}$. If an element was edited in $m$ rounds, its weight is $2^m$, hence
$$
 m\le\lg n+T'/(q\log 2)<3T'/q.
$$
The uniform average of the recorded bases therefore has each remaining edit marginal at most $3/q$. It has all the forced edits and expected distance exactly $R$ from $A$.

## 4. Rounding at a successful node

Only the analysis assumes $O$ was available. For each input write $U_i=A_i\triangle A$ and $d_i=d(A,A_i)$. Then
$$
d(B,A_i)=d(B,A)+d_i-|X(B)\cap U_i|.
$$
Consequently $|F\cap U_i|\le\min(d_i,2R)$, by using $B=O$ and $d(O,A_i)\ge R$.

Split $U_i\setminus F$ into its two sides $A_i\setminus A$ and $A\setminus A_i$, removing forced coordinates from both. Denote these two residual sets by $T_{i,+},T_{i,-}$. Each has size at most $d_i$. Put $p_e=x_e$ off $A$ and $p_e=1-x_e$ on $A$, and set
$$
t_i=\left\lfloor\frac{\max(2R,d_i)}{4b}\right\rfloor+1\ \ge\ t.
$$
In the average from §3, for each side $T_{i,\pm}$ we have
$$
z^{-t_i}\prod_{e\in T_{i,\pm}}(1+(z-1)p_e)
\le z^{-t_i}\exp(3z d_i/q)
\le (2/z)^{t_i}\le\frac1{4k(n+1)} .
$$
Indeed $3zd_i/q=d_i/(16b)<t_i/4$ and $\exp(1/4)<2$.

Apply §1 to the potential
$$
R-\sum_{e\notin A} x_e+
(n+1)\sum_{i,\pm} z^{-t_i}
\prod_{e\in T_{i,\pm}}(1+(z-1)p_e).
$$
It starts at most $1/2$. At the final basis, a side with $t_i$ or more residual edits would contribute at least $n+1$, which even the affine part cannot offset. Also $d(B,A)\ge R$ by integrality. Thus
$$
d(B,A_i)\ \ge\
 R+d_i-\min(d_i,2R)-\frac{\max(2R,d_i)}{2b}
 \ \ge\ (1-1/b)R.
$$
For $d_i\le2R$ this is immediate, and above $2R$ the right side of the first inequality increases with $d_i$. In particular we do not have to preserve the exact anchor distance in rounding.

## 5. Running time

Let $m=2R-|F|$. A child reducing the budget by $j$ has at most $\binom{qj}{j}\le(3q)^j$ possible labels for that value of $j$. The total nodes below a node of budget $m$, including itself, are at most $(9q)^m$. For $m=0$ there is only the root. For $m>0$ the induction step uses $1+(9q)^m\sum_{j=1}^m3^{-j}\le(9q)^m$. Charging **by edits forced**, rather than by depth, avoids a factor exponential in $R\log R$.

We have $z\le4(4k(n+1))^{1/t}$, $2R/t<4b$ and $R<h^2L$. Hence
$$
(9q)^{2R}\le(1728 b)^{2h^2 L}(4k(n+1))^{4b}.
$$
For fixed accuracy this is polynomial in $n,k$. The per-node work is also polynomial. There are at most $T'$ bases to merge, with at most $n$ exchanges per merge. Weights have polynomial bit length by the explicit update counts. The averages keep the same denominator throughout each merging process and all potential comparisons are rational products and sums of polynomial size. The same statements hold for the large-optimum algorithm with $T$ rounds. Trying all anchors and all values of $R$ preserves polynomial time.

The weighted intersection step uses the classical polynomial algorithm for two matroids. The merging rule uses the exchange argument of Chekuri, Vondrák and Zenklusen. The large-scale use of fractional solutions and rounding is already in Goswami et al. The batch search and the small-radius potential remove the quasi-polynomial enumeration in their Theorem 4.16.
