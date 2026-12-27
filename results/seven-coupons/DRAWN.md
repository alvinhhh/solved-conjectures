# Minimum mean when three coupons are drawn

**Theorem.** Take independent draws from any one probability law on the triples of seven coupons. Let $T$ be the first draw by which all points have appeared. Define
$$
 P(X)=52X^4-66X^3+117X^2+36X-27,\qquad
 P(a)=0,\quad 37/100<a<371/1000,\quad b=(1-a)/4.
$$
Then
$$
 \mathbb E T\ \ge\ M=\frac1a+\frac7{3(1-a)}-\frac{16}{3+a}+3
 =4.658629441233\ldots.
$$
There are exactly 35 minimizing laws. Choose any triple $A$ with mass $a=0.37029456550\ldots$ and give each of the four triples inside its complement mass $b=0.15742635862\ldots$. All other probabilities vanish.

This answers the $(7,4)$ expected-time question in [Zderzhikov and Shabanov, §8](https://arxiv.org/pdf/2611.38970v1#page=38) and proves the seven-coupon case of [Schilling's Conjecture 6.2.2](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=81). In her notation $k=1$, $\alpha^*=b$ and $\beta=a$. We use the partition described immediately below her formula and in the [example on p. 71](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=79). In the displayed index range on p. 73 the upper endpoint must read $(n-1)/3=k+1$ for that description. The printed $(3k-1)/3$ would omit the entire three-point block at $k=1$. The result here is for $n=7$ only.

## Attainment and the parameter

For the proposed family with probabilities $x$ and $y=(1-x)/4$, completion requires $A$ and at least two different complementary triples. Failure by draw $j\ge1$ has probability
$$
 (4y)^j+4(x+y)^j-3x^j-4y^j.
$$
The first term counts words without $A$. For words with $A$ and at most one complementary label, sum over those four choices and remove the overcounts and the four constant complementary words. Summing failures and adding the initial 1 gives the expression for $M$ with $a$ replaced by $x$. It diverges at both ends and its second derivative is positive on $(0,1)$, since $14/[3(1-x)^3]>32/(3+x)^3$. Multiplying its derivative by $3x^2(1-x)^2(3+x)^2$ gives $P(x)$. Rational substitution gives opposite signs at the two stated endpoints. The unique minimizing parameter within the family is therefore $a$.

## Reduction to two cubic inequalities

Assume the mean is finite. Equivalently, each coupon has positive hit probability, since the maximum of the seven first hit times is bounded by their sum. Condition on a first triple of positive probability and project all future draws onto the remaining four points. Identify these with $[4]$ and let $q$ be the projected law. It is supported on the 15 proper subsets, including the empty set. Let $T(S)$ denote the mean number of fresh draws to cover $S\subseteq[4]$. In particular
$$
 (1-q(\varnothing))T([4])=1+\sum_{Y\ne\varnothing} q(Y)T([4]\setminus Y).
$$

Given projected sets $Y,Z$, put $n=4-|Y|$, $j=|Z\setminus Y|$ and
$$
 R=\frac{3j-\mathbf{1}_{0<j<n}}{3n},\qquad
 (t_1,t_2,t_3,t_4)=(1/(3b),5/2,1/a,0),\qquad
 H(Y,Z)=1+2t_n-t_n^2 R+\frac9{20}\mathbf{1}_{n=3,\ j=1}.
$$
For every nonempty $Y$ we have
$$
 T([4]\setminus Y)\ge \mathbb E_{Z\sim q} H(Y,Z)-1. \tag{1}
$$

* For one point, the time has mean $1/u$ at hit rate $u=\mathbb E R$. Use $1/u\ge2t_1-t_1^2u$.
* For two points let $u,v$ be the probabilities of hitting at least one and both. The individual hit rates sum to $u+v$. Inclusion-exclusion and the harmonic mean inequality bound the expectation below by $4/(u+v)-1/u$. This is at least $3/(u+2v)$, since the numerator of their difference over $u(u+v)(u+2v)$ is $2v(u-v)$. Now $\mathbb E R=(u+2v)/3$ and we use the same tangent with $t_2$.
* For three points, (1) is the [three-point estimate](CONTINUATION.md), including the $9/20$ term. Empty draws in this projection are allowed.

At $Y=\varnothing$, $H(Y,Z)=1$. Thus the right hand side in the recurrence is bounded below by $\mathbb E_q H(Y,Z)$.

The [finite certificate](CERTIFICATE.md) constructs a single symmetric function $G$ of two projected sets. With three independent samples in each line, it proves
$$
 \begin{aligned}
 \mathbb E_q[H(Y,Z)-\mathbf{1}_{X\ne\varnothing}G(Y,Z)] &\ge0,\\
 \mathbb E_p[1-M+G(Y\setminus X,Z\setminus X)] &\ge0 .
 \end{aligned}
$$
Here $p$ is the law on the original seven-point space. The second line is independent of the choice of labels on the complement. Apply the first line conditionally on each first triple, then divide by $1-q(\varnothing)>0$. This gives $T([4])\ge\mathbb E_qG(Y,Z)$. Add the initial draw and average over the first triple. The second line now gives the theorem's bound.

## All equality cases

The second inequality is obtained by subtracting nonnegative expectations and leaving a nonnegative symmetric remainder. The [exact check](mean.py) finds it strictly positive outside the five unordered types realized in the proposed support. For three original triples, record their three pairwise intersection sizes in increasing order, followed by the common intersection size. These five types are
$$
 (0,0,2;0),\quad(0,0,3;0),\quad(2,2,2;1),\quad(2,2,3;2),\quad(3,3,3;3).
$$
Thus at equality no two support triples meet in one point, by considering a word with one triple repeated.

There must be two disjoint support triples. Otherwise fix two different ones $C,D$. They meet in two points. Any third distinct triple $E$ meets both in two, with common intersection of size one. Inclusion-exclusion gives $|C\cup D\cup E|=4$, so the entire support lies inside $C\cup D$ and cannot cover seven points. With just one supported triple coverage also fails.

For disjoint support triples $C,D$ every further triple must consist of two points on one side and the remaining seventh point. Both choices of side cannot occur because the two resulting triples would meet just at that point. We have an isolated triple $A$ and some triples in its four-point complement. Coverage requires $0<p(A)<1$. For each $j$, condition on how many of the $j$ draws land in the complement. Given $m\ge2$ such draws and at least one $A$, success has probability $1-\sum_i u_i^m$ in terms of the four conditional probabilities. This is uniquely maximal at equal weights by strict convexity. At $j=3$ the event $m=2$ has positive probability. Consequently a minimizing law has all four weights equal. The parameter calculation finishes the proof.
