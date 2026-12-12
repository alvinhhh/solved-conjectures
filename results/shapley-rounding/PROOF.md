# Majority rounding for Shapley–Shubik power

We bound the change in each retained voter’s power when a coalition of retained voters wins exactly if it wins with a strict majority of the possible coalitions of discarded voters.

Kurz asks for a Shapley–Shubik analogue of the Alon–Edelman theorem in [*On the inverse power index problem*, p. 5](https://arxiv.org/pdf/1211.6353#page=5) and [p. 14](https://arxiv.org/pdf/1211.6353#page=14). We prove the Shapley–Shubik part of [Conjecture 12 in *Ready for the design of voting rules?*, p. 6](https://arxiv.org/pdf/1405.0823#page=6), using the specific rounding rule of [Definition 4.8](https://arxiv.org/pdf/1402.0988#page=13) and the local approximation criterion of [Definition 4.11](https://arxiv.org/pdf/1402.0988#page=14) in *The inverse problem for power distributions in committees*.

## Theorem

Let $v$ be a monotone Boolean game on a finite set $N$ of $n$ voters. Fix a retained set $K$ of size $1\le k<n$ and write $R=N\setminus K$. A simple game has $v(\varnothing)=0$ and $v(N)=1$. We allow the two constant games as well.

For each $A\subseteq K$, the section at $A$ is the game on $R$ that assigns $v(A\cup B)$ to $B\subseteq R$. Set $g(A)=1$ if a strict majority of the $2^{|R|}$ coalitions in that section win, and set $g(A)=0$ otherwise. In particular, ties round to zero. The rounded game is $v'(S)=g(S\cap K)$.

Write $\phi_i$ for Shapley–Shubik power and define

$$
\delta=\sum_{i\in R}\phi_i(v),\qquad
C_k=2+2\cdot 2^k,\qquad D_k=1+kC_k.
$$

Then $v'$ is monotone and Boolean, preserves every constant section, and makes all voters in $R$ null. Moreover,

$$
\begin{aligned}
|\phi_i(v')-\phi_i(v)| &\le C_k\delta &&(i\in K),\\
\|\phi(v')-\phi(v)\|_1 &\le D_k\delta.
\end{aligned}
$$

If $v$ is simple and $D_k\delta<1$, then $g$ is a simple game on $K$. For every simple input, regardless of $\delta$, there exists a simple game on $K$ whose power vector, extended by zeros on $R$, has distance at most $2D_k\delta$ from $\phi(v)$.

## Power as an integral

Under bias $t$, include each voter independently with probability $t$. A voter swings when adding that voter to the selected coalition of the others changes the outcome from losing to winning. The integral of the swing probability from zero to one is the probability of being pivotal in a uniform random order.

Indeed, a given set of $j$ other voters is exactly the selected coalition with probability $t^j(1-t)^{n-1-j}$. Write $I(j,m)=\int_0^1 t^j(1-t)^m\,dt$. Integration by parts for $j>0$ gives $I(j,m)=jI(j-1,m+1)/(m+1)$, and $I(0,m)=1/(m+1)$. Thus

$$
I(j,n-1-j)=\frac{j!(n-1-j)!}{n!}.
$$

Exactly $j!(n-1-j)!$ orders put that precise set before the voter. Summing over swinging sets proves the integral formula. In a simple game each order has exactly one pivotal voter, so the powers are nonnegative and sum to one. In a constant game all powers vanish.

## Conditioning on the retained coalition

Let $q_A(t)$ be the probability that the section at $A$ wins under bias $t$ on $R$. It is a polynomial, and $g(A)=1$ exactly when $q_A(1/2)>1/2$. Define

$$
w_A(t)=t^{|A|}(1-t)^{k-|A|},\qquad
u_{i,A}(t)=t^{|A\setminus\{i\}|}(1-t)^{|(K\setminus A)\setminus\{i\}|}
\quad(i\in K).
$$

The derivative $q_A'(t)$ is the sum of the swing probabilities of voters in $R$ within this section. To see this, give every voter a separate inclusion probability. The winning probability is affine in each variable, and its partial derivative is the difference between the winning probabilities with that voter present and absent. By monotonicity this difference is the swing probability. Setting all variables equal to $t$ and applying the chain rule gives the claim. In particular $q_A'\ge0$.

Conditioning on $A$ for each discarded voter and summing yields

$$
\delta=\sum_{A\subseteq K}\int_0^1 w_A(t)q_A'(t)\,dt. \tag{1}
$$

For a retained voter $i$, condition instead on the coalition of $K\setminus\{i\}$. Each such coalition $B$ contributes a difference of section probabilities at $B\cup\{i\}$ and $B$. In the rounded game these probabilities are $g(B\cup\{i\})$ and $g(B)$. The two terms have the same weight, since $u_{i,A}$ ignores membership of $i$. Taking absolute values and summing over the two possible memberships gives

$$
|\phi_i(v')-\phi_i(v)|
\le \sum_{A\subseteq K}\int_0^1
u_{i,A}(t)\,|q_A(t)-g(A)|\,dt. \tag{2}
$$

## The cost of rounding one section

For any monotone Boolean event with probability polynomial $q$,

$$
q(t)(1-q(t))\le t(1-t)q'(t). \tag{3}
$$

Induct on the number of variables. The constants satisfy (3). Splitting on one variable gives $q=(1-t)\ell+th$ with $0\le\ell\le h\le1$. The variance decomposes as

$$
q(1-q)=(1-t)\ell(1-\ell)+th(1-h)+t(1-t)(h-\ell)^2.
$$

Apply induction to the first two terms and use $(h-\ell)^2\le h-\ell$. The resulting upper bound is $t(1-t)$ times $(1-t)\ell'+th'+h-\ell=q'$.

Fix $i\in K$ and $A\subseteq K$. Write $q=q_A$, $w=w_A$ and $u=u_{i,A}=t^a(1-t)^b$, where $a+b=k-1$. Since $w$ equals either $tu$ or $(1-t)u$, we have $t(1-t)u\le w$. Consequently (3) gives

$$
u q(1-q)\le wq'. \tag{4}
$$

Suppose first that $q_0=q(1/2)\le1/2$. Then $g(A)=0$. On $[0,1/2]$ monotonicity gives $q\le1/2$, so $uq\le2wq'$. On $[1/2,1]$ we have $q\ge q_0$ and

$$
q\le 2q(1-q_0)=2q(1-q)+2q(q-q_0)
\le 2q(1-q)+2(q-q_0).
$$

To control the last term put $H(t)=(1-t)^{b+1}$. On this upper half,

$$
-H'(t)=(b+1)(1-t)^b\ge u(t),\qquad
H(t)\le 2^{a+1}t(1-t)u(t)\le 2^{a+1}w(t).
$$

The second estimate uses $(2t)^{a+1}\ge1$. Since $H(1)=0$ and $q-q_0$ vanishes at $1/2$, integration by parts gives

$$
\int_{1/2}^1 u(q-q_0)\,dt
\le \int_{1/2}^1 (-H')(q-q_0)\,dt
=\int_{1/2}^1 Hq'\,dt
\le 2^{a+1}\int_{1/2}^1 wq'\,dt.
$$

Combining the two halves with (4), and using $a+1\le k$, proves

$$
\int_0^1 u\,|q-g(A)|\,dt\le C_k\int_0^1 wq'\,dt. \tag{5}
$$

If $q(1/2)>1/2$, the dual event on $R$ assigns $1-v(A\cup(R\setminus B))$ to $B$. It is monotone with probability $q^*(t)=1-q(1-t)$, derivative $q'(1-t)$ and midpoint value below $1/2$. Apply the preceding case to $q^*$ with weights $u(1-t)$ and $w(1-t)$. The exponents interchange, so the same $C_k$ applies. Substituting $1-t$ for $t$ yields (5) for $g(A)=1$.

## From sections to games

Combining (1), (2) and (5) gives the individual bound. If one retained coalition contains another, it wins with every outside coalition that makes the smaller coalition win. Thus rounding preserves monotonicity, and unanimous sections keep their value. Since $v'$ depends only on $S\cap K$, all discarded voters are null. Their total absolute change is exactly $\delta$. Adding the $k$ retained bounds gives $D_k\delta$.

The absolute change in total power is bounded by this same norm. Thus if the discarded power is at most $\varepsilon$ times the original total, the two estimates in Definition 4.11 hold with quality functions $f_1(k)=C_k$ and $f_2(k)=D_k$ on simple games with the constants adjoined.

For simple input, failure of either endpoint condition would force the monotone Boolean output to be constant. Its power vector would then have distance one from the input. This proves simplicity when $D_k\delta<1$. Deleting null voters preserves the retained powers because the relative order on $K$ is uniform. If $D_k\delta\ge1$, choose a dictator in $K$ for the existence assertion. Two probability vectors have distance at most $2\le2D_k\delta$.

The majority rule also preserves weightedness whenever the output is simple. For a game won at or above a quota, sort all outside coalition weights with multiplicity. A retained coalition passes the strict majority test exactly when its weight plus the lower median outside weight reaches the quota. Subtract this median from the quota and give the discarded voters weight zero. For complete games, every desirability comparison between retained voters holds for each fixed outside coalition and therefore survives majority rounding. The discarded voters are all null, so the resulting order remains complete.
