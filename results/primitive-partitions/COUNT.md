# Counting by the exact sum of the parts

A primitive set is a finite set of distinct positive integers in which no member divides another. In this section allow the empty set and singletons. Write $w(A)=\sum_{a\in A}a$. For a fixed real $z>0$ define
$$
   a_n(z)=\sum_{w(A)=n}z^{|A|},\qquad
   S_n(z)=\sum_{j=0}^n a_j(z),\qquad
   Z_z(t)=\sum_{n\ge0}a_n(z)e^{-tn}\quad(t>0).
$$
The sums over $A$ here and below are restricted to primitive sets. Logs are natural.

**Theorem.** There is a constant $K(z)>0$ given by finite approximations with explicit error bounds below. As $n\to\infty$,
$$
   \log a_n(z)\sim\log S_n(z)\sim 2\sqrt{K(z)n}.
$$
The same logarithmic equivalent holds when we require at least two parts. In particular this gives the growth of $g(n)$ in the [first question of Bratotini and Lewinter, p. 25](https://ijeijournal.com/papers/Vol13-Issue1/13012325.pdf#page=3), by taking $z=1$.

The [OEIS sequence A303362](https://oeis.org/A303362) records the unweighted exact counts with singletons. The argument below uses the small-prime decomposition familiar from counting primitive subsets of an interval. See [Angelo](https://math.colgate.edu/~integers/s25/s25.pdf), [McNew, Theorems 2–3](https://arxiv.org/abs/1808.04923), [Liu, Pach and Palincza](https://arxiv.org/abs/1805.06341) and [Davis, Remark 2](https://arxiv.org/html/2604.17613v1#S2). The weight here also depends on the sum of the actual integers, so a dilation changes the partition function of a component. The last step enforces the exact sum without assuming that $a_n$ is monotone. [Avidon](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i1r2) studies the restriction to powers of 2 times powers of 3. [Schmutz](https://doi.org/10.1016/0012-365X(90)90181-G) imposes pairwise coprimality, which excludes such primitive pairs as 6 and 10.

## A finite formula for the constant

We prove $t\log Z_z(t)\to K(z)$ as $t\downarrow0$. The full sum is finite by the unrestricted product bound $\prod_{b\ge1}(1+ze^{-tb})$. Retain only parts with $\lambda\le tb\le M$, where $0<\lambda<1<M$. Removing all other entries from any set preserves primitivity. Thus the loss in $t\log Z_z(t)$ is bounded by
$$
  \lambda\log(1+z)+ t z\sum_{b>M/t} e^{-tb},
$$
whose upper limit is at most $\lambda\log(1+z)+ze^{-M}$.

Let $P$ be the product of the primes at most $M/\lambda$, $\rho=\prod_{p\mid P}(1-1/p)$, and $\mathcal S$ the set of positive integers having all prime factors in $P$, including 1. Write $b=rs$ with $(r,P)=1$, $s\in\mathcal S$. Comparable retained parts have the same $r$, since their integer ratio is at most $M/\lambda$. Conversely, in each fixed $r$ divisibility is exactly divisibility of the $s$ values. The restricted partition function factors over $r$.

Also impose $s\le H$, where $H$ is a positive integer. This loses at most
$$
     M\log(1+z)\sum_{s\in\mathcal S,\ s>H} \frac1s
$$
in the scaled logarithm. Indeed there are at most $M/(ts)$ possible multipliers $r$. The tail is explicitly $\rho^{-1}-\sum_{s\in\mathcal S,\ s\le H}1/s$ by the finite Euler product.

Define the finite sum
$$
 Z_H(u)=\sum_{\substack{C\subseteq\mathcal S\cap[1,H]\ \mathrm{primitive}\\
                  \lambda\le us\le M\ \mathrm{for\ all}\ s\in C}}
                  z^{|C|}\exp(-u\,w(C)).
$$
For these cutoffs the scaled logarithm is $t\sum_{r\le M/t,\ (r,P)=1}\log Z_H(tr)$. The integrand is bounded and piecewise continuous, with breakpoints among $\lambda/s$ and $M/s$. Ordinary Riemann sums on the residue classes modulo $P$ give the limit
$$
                    K_{\lambda,M,H}(z)=\rho\int_0^M\log Z_H(u)\,du .
$$
Consequently the lower limit of the original scaled logarithm is at least $K_{\lambda,M,H}(z)$, and its upper limit is at most this value plus
$$
 \lambda\log(1+z)+ze^{-M}
 +M\log(1+z)\left(\rho^{-1}-\sum_{s\in\mathcal S,\ s\le H}\frac1s\right).
$$
This error can be made arbitrarily small by first fixing $\lambda,M$, then taking $H$ large enough for those choices. More precisely, choose $\lambda$ small and $M$ large to control the first two terms before choosing $H$. On each interval of continuity of $\log Z_H$, the absolute derivative is bounded by $\sum_{s\le H}s$ by logarithmic differentiation, so quadrature can also be bounded explicitly for computable $z$. Finally, every subset of $(1/t,2/t]$ is primitive, giving $K(z)\ge\log(1+ze^{-2})>0$.

## From the limit to a budget on the sum

Suppress $z$ and write $K=K(z)$. For $t=\sqrt{K/n}$, the inequality $S_n\le e^{tn}Z(t)$ gives the upper bound. For the lower bound put probability $a_j e^{-tj}/Z(t)$ at $j$, and denote the resulting random integer by $J$. For $0<\eta<1$ and $0<q<1$, exponential Markov bounds give
$$
\begin{aligned}
 t\log\Pr\{J\ge(1+\eta)K/t^2\}
   &\le K[-q(1+\eta)+(1-q)^{-1}-1]+o(1),\\
 t\log\Pr\{J\le(1-\eta)K/t^2\}
   &\le K[q(1-\eta)+(1+q)^{-1}-1]+o(1).
\end{aligned}
$$
Indeed the exponential moments are $Z((1-q)t)/Z(t)$ and $Z((1+q)t)/Z(t)$. Both displayed main terms are negative for sufficiently small fixed $q>0$. Now set $t=\sqrt{(1+\eta)K/n}$. On a set carrying probability $1-o(1)$ we have $(1-\eta)K/t^2\le J\le n$. Undoing the tilt there yields
$$
 S_n\ge (1-o(1))Z(t)\exp((1-\eta)K/t).
$$
Letting $\eta$ decrease to zero proves the summatory equivalent.

## Filling the exact sum

Fix $0<\epsilon<1$. Begin with all primitive sets with sum at most $(1-\epsilon)n$. By Bertrand's postulate choose different primes $p,q\asymp n^{3/10}$, for instance in two successive disjoint dyadic intervals. Delete all parts outside $[n^{9/20},n^{11/20}]$, and all parts divisible by $p$ or $q$. Write $B$ for the remaining set.

The deleted small parts occupy at most $n^{9/20}$ places. There are at most $n^{9/20}$ large parts by the sum bound. Within the interval, $O(n^{1/4})$ integers are divisible by one of the chosen primes. Thus $O(n^{9/20})$ parts were lost. For each $B$ the number of possible originals is at most $\exp(O(n^{9/20}\log n))$, by recording the deleted values in $[1,n]$. The ratio $z^{|A|}/z^{|B|}$ is likewise at most $\exp(O_z(n^{9/20}))$. Both costs are $\exp(o(\sqrt n))$.

Let $D=n-w(B)$, so $\epsilon n\le D\le n$. Use three new summands
$$
              p^2 x,\qquad q^2 y,\qquad pq\,v.
$$
Choose $x$ in the residue class $p^2x\equiv D\pmod q$ and $y$ in the class $q^2 y\equiv D\pmod p$. Then $v=(D-p^2x-q^2y)/(pq)$ is integral. Take four consecutive choices of $x$ in its progression starting at or just above $D/(3p^2)$, and similarly four choices of $y$ at $D/(3q^2)$. Uniformly all three summands are $D/3+O(n^{9/10})$. Each pairwise equality cuts out at most four of the sixteen choices, since each is a nonconstant linear equation with a nonzero coefficient of $y$. Some choice therefore gives three distinct positive integers. They are within a factor strictly smaller than two of one another for sufficiently large $n$.

All three exceed every member of $B$. If a member of $B$ divided any of them it would divide $x$, $y$ or $v$ by coprimality. These positive integers are $O(n^{2/5})$, smaller than $n^{9/20}$. Thus the enlarged set is primitive. Choose one valid completion for each $B$. Its three largest members are exactly the additions, so different $B$ give different completions.

The total weight of the completions is at least $z^3\exp(-o(\sqrt n)) S_{\lfloor(1-\epsilon)n\rfloor}(z)$. They all have at least three parts. The result follows by taking logs, then letting $\epsilon\downarrow0$ and using the summatory upper bound.
