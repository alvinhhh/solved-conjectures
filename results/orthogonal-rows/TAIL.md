# Short row cycles and a bound for the exceptional primes

Use the notation of [the main proof](PROOF.md). Two short constructions show that the positive tail $\delta_B$ decays faster than every negative power of $B$. In particular the average of $\mu(p)^s$ over the odd primes up to $X$ tends to a finite limit for every fixed real $s>0$.

## Two constructions

Let $d$ be a positive integer. Suppose $t$ in the prime field satisfies one of
$$
 t^2=-d,\qquad t^2=t-d .
$$
Assume $p>d^2+d$. Use two lists $U_i=i$ and $V_i=i+t$ of field elements. In the first case take $0\le i\le d$ in both lists. In the second take $0\le i<d$ in the first and $-1\le i<d$ in the second. The entries are distinct within and across lists. Indeed equality across lists gives $t=j$ with $-d\le j\le d$. For the first case $0<j^2+d\le d^2+d$. In the second, $1-d\le j\le d$, so $0<j(j-1)+d\le d^2$. Neither integer is divisible by $p$. These bounds also exclude slopes zero and one.

Let $f$ traverse the $U$ list in increasing order and then the $V$ list in decreasing order, returning to zero at the end. Put
$$
 g(y)=y+t(f(y)-y).
$$
At each nonterminal index of each traversal, $g(U_i)=V_i$ and $g(V_i)=U_i$, respectively. The two remaining images are
$$
\begin{array}{c|cc}
 &\text{last } U&\text{last } V\\ \hline
t^2=-d&g(U_d)=U_0&g(V_0)=V_d\\
t^2=t-d&g(U_{d-1})=V_{-1}&g(V_{-1})=V_{d-1}.
\end{array}
$$
Thus $g$ is also a permutation. Extend $f,g$ by the identity off the lists. With $x=f(y)$, take $\pi(x)=g(y)$ and $\tau(x)=y$. Then $\pi(x)=tx+(1-t)\tau(x)$ and every listed point moves. We obtain
$$
 \mu(p)\le 2d+2\quad\text{if }-d\text{ is a square},\qquad
 \mu(p)\le 2d+1\quad\text{if }1-4d\text{ is a square}.
$$
The two displayed square tests refer to $\mathbb F_p$. Every listed point moves since $\pi(x)-x=(t-1)(x-y)\ne0$. Distinctness of the indicated points suffices. The cutoff need not be sharp.

## Density and moments

Let $D=\lfloor (B-2)/2\rfloor\ge1$ and let $\pi_{\rm pr}(D)$ count the rational primes at most $D$. For $p>D^2+D$ to have $\mu(p)>B$, the first construction requires $-1$ to be a nonsquare, and $-q$ to be a nonsquare for every prime $q\le D$. Equivalently
$$
 p\equiv3\pmod4,\qquad \left(\frac{q}{p}\right)=1\quad(q\le D,\ q\text{ prime}).
$$
These restrictions have joint density $2^{-1-\pi_{\rm pr}(D)}$. To check independence, use the modulus $M(D)=8\prod_{3\le q\le D,\ q\ {\rm prime}}q$. The restriction modulo four keeps two of the four odd residues modulo eight. If $D\ge2$, testing two keeps only seven modulo eight. Given $p\bmod4$, quadratic reciprocity selects exactly half the nonzero residues modulo each odd $q$. The Chinese remainder theorem and equidistribution in reduced residue classes now give
$$
 0<\delta_B\le 2^{-1-\pi_{\rm pr}(D)}.
$$

For the assertion about moments one needs uniformity as $B$ grows. Let $\mathbb P_X$ be uniform measure on odd primes up to $X$. By [Cavenagh, Donovan and Demirkale, Theorem 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p15/pdf/#page=7) there is a constant $A\ge1$ with $\mu(p)\le A\log p$ for all odd primes, increasing $A$ for any exceptions. One can recover this estimate directly from their Theorem 16 ([preprint, Theorem 5.1](https://arxiv.org/pdf/1607.04429v2#page=9)), which gives a Latin trade of size $O(\log p)$ in which every used symbol occurs twice. The two new occurrences of each symbol $s$ occupy the opposite corners of the rectangle defined by its old cells. The old entries $a,b$ at the new cells therefore satisfy $a+b=2s$ and neither equals $s$. In the bipartite multigraph with edges from $s$ to $a,b$, every used symbol has degree two on each side, by equality of shapes. Alternate the edges around the even cycles to obtain two permutations $\pi,\tau$ with $\pi(s)+\tau(s)=2s$. Extend by the identity elsewhere. This gives the required row permutation at slope two.

For large $B$ use the preceding necessary restrictions with $D'=\lfloor B/(10A)\rfloor$ in place of $D$. Indeed $D'\le D$ and $\mu(p)>B$ implies $p>\exp(B/A)>(D')^2+D'$.

If the event is nonempty, $X>\exp(B/A)$. For $B$ sufficiently large the prime number theorem gives $\log M(D')\le 2D'\le\tfrac12\log X$. By the [Montgomery–Vaughan form of Brun–Titchmarsh](https://math.dartmouth.edu/~carlp/aks240817.pdf#page=36) every reduced class modulo $M=M(D')$ contains at most $4X/(\varphi(M)\log X)$ primes up to $X$. All primes in the event are coprime to $M$. Sum over the allowed classes and divide by the number of odd primes up to $X$. Thus for absolute positive constants $c,C$ and all large $B$,
$$
 \mathbb P_X(\mu>B)\le C\,2^{-\pi_{\rm pr}(D')}\le C\exp(-cB/\log B),
$$
uniformly in $X\ge3$, including when the event is empty. For $B\ge1$ the increment $(B+1)^s-B^s$ is $O_s(B^{s-1})$ by the mean value theorem. Each fixed tail converges by the main theorem, so dominated convergence gives
$$
 \lim_{X\to\infty}\mathbb E_X[\mu^s]
   =\sum_{B=0}^\infty\big((B+1)^s-B^s\big)\delta_B<\infty
$$
for every fixed $s>0$, with $\delta_0=\delta_1=1$. This is an average over primes of the minimum over slopes. The typical-slope estimate in the main proof averages over a different parameter.

## The first three nontrivial tails

For $p>7$ the first three tests are exact.
$$
\begin{aligned}
 \mu(p)>3 &\iff p\equiv2\pmod3,\\
 \mu(p)>4 &\iff p\equiv11\pmod{12},\\
 \mu(p)>5 &\iff p\equiv11\pmod{12},\quad p\not\equiv1\pmod5,\quad
                         p\bmod7\in\{3,5,6\}.
\end{aligned}
$$
Consequently $\delta_3=1/2$, $\delta_4=1/4$ and $\delta_5=3/32$. The first criterion is already [Theorem 15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p15/pdf/#page=6) in this range.

Here is the finite calculation for necessity. In (1) the three indices $i,P(i),Q(i)$ are pairwise distinct. A pair of such permutations is automatically transitive when $m\le5$ since each orbit has at least three elements. Fix $P$ up to cycle type and enumerate $Q$. For $m=3,4,5$ the numbers of pairs after this normalization are $1,6,25$. There is no pair for $m=2$. With $f=t^2-t+1$, $h=t^2-t+2$ and $\Phi_5(z)=1+z+z^2+z^3+z^4$, the cofactor lists up to sign and powers of $t,t-1$, with repetitions suppressed, are

| $m$ | Remaining polynomials |
|---|---|
| 3 | $f$ |
| 4 | $2,\ t^2+1,\ (t-1)^2+1,\ 2t^2-2t+1$ |
| 5 | $f^2,\ h,\ t^2h(1/t),\ 2t^2-3t+2,\ \Phi_5(-t),\ (1-t)^4\Phi_5(t/(1-t)),\ (t-1)^4\Phi_5(1/(t-1))$ |

The [checker](verify.py) forms each principal minor by the signed permutation formula. The three quadratics on the four-row line have discriminant $-4$. The new quadratics on the five-row line have discriminant $-7$. The cyclotomic terms need an element of order five. A factor $f^2$ can add no new prime to the test through five.

Conversely a primitive third, fourth or fifth root $u$ gives the corresponding support by the subgroup construction in the main proof, which works for any order greater than two. When $-7$ is a square, the second list construction with $d=2$ gives five rows. Quadratic reciprocity gives $(-7/p)=(p/7)$. Counting reduced residue classes proves the claims. The test concerns at most the indicated number of rows, so it needs no assertion that every singular five-row pattern has distinct coordinates.
