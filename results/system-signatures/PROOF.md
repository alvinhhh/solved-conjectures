# Signature support does not force stochastic order preservation

E. Amini-Seresht, B.-E. Khaledi and S. Kochar, [Some new results on stochastic comparisons of coherent systems using signatures](https://doi.org/10.1017/jpr.2019.89), *Journal of Applied Probability* **57** (2020), 156–173, state two conjectures with three assertions on [p. 170](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=15). The conclusion on p. 172 singles out $n>5$. All three assertions fail for every $n\ge 6$. The same examples show that the proposed support restrictions do not guarantee the corresponding stochastic comparisons.

## Statements

A coherent system is a monotone Boolean function of its working components, with every component relevant. We use the [order and hazard conventions on p. 157](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=2). For independent identically distributed continuous lifetimes, let $p_i$ be the probability that failure of the system occurs at component failure number $i$. Its signature has support $[j,k]$ if $p_i>0$ exactly for $j\le i\le k$. Write
$$
H_i=(n-i+1)\frac{p_i}{\sum_{a=i}^n p_a},
\qquad
D_i=i\frac{p_i}{\sum_{a=1}^i p_a}
$$
where the denominators are positive. Every ratio used in a violation below has a positive denominator.

The assertions on p. 170 refer to [Theorem 2.1, p. 164](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=9).

1. Support $[1,k]$ with $k<n$ should imply that $H_i$ is nondecreasing, their (9).
2. Support $[j,n]$ with $j>1$ should imply that $D_i$ is nonincreasing, their (10).
3. Support $[j,k]$ with $2<j<k<n-1$ should suffice for the signature conditions in part (c). In particular, (c)(i) requires $u\Phi'(u)/\Phi(u)$ to be positive and nonincreasing on $(0,v)$ for some $0<v<1$.

Here $R(u)$ is the probability of system success when each component works independently with probability $u$, and $\Phi(u)=uR'(u)$. To see the latter identification directly, the system survival function is $R(S(t))$ for component survival $S$, so the system density is $h(t)S(t)R'(S(t))$ for component hazard $h$. This identifies the multiplier of $h$ in the proof on [p. 165](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=10). The random permutation of component labels is uniform and independent of the ordered lifetimes by exchangeability and continuity. Conditioning on the failure rank therefore gives
$$
\Phi(u)=\sum_{i=1}^n i\binom ni p_i (1-u)^{i-1}u^{n-i+1}.
$$
Indeed rank $i$ gives survival $\sum_{a=0}^{i-1}\binom na(1-u)^a u^{n-a}$, whose derivative telescopes to $i\binom ni(1-u)^{i-1}u^{n-i}$. Expanding the powers of $1-u$ in the displayed formula yields the coefficient
$$
 [u^{n-j}]\Phi(u)=(n-j)\binom nj\sum_{i=j}^{n-1}p_{i+1}(-1)^{i-j}
 \binom{n-j-1}{n-i-1}\qquad (0\le j<n).
$$
This is the summation on p. 164 restricted to defined indices. Its printed upper limit $n$ would refer to $p_{n+1}$, which does not exist. The constant term of $\Phi$ is zero.

## A single construction for every relevant support

**Theorem.** For every $1\le j<k<n$ with $k\ge3$ there is a coherent system with exact support $[j,k]$ such that
$$
H_{k-1}>H_k,\qquad
\frac{u\Phi'(u)}{\Phi(u)}
\ \text{is strictly increasing for all sufficiently small }u>0 .
$$

Put $r=n-k+1\ge2$. On the $n$ components choose sets $B,J$ of sizes $r,j$ with exactly one common element $b$. This is possible since $r+j\le n$. Declare the working set $A$ successful precisely when
$$
 B\subseteq A
 \quad\text{or}\quad
 (|A|\ge r+1\ \text{and}\ A\cap J\ne\varnothing).
\tag{1}
$$
This rule is monotone. Every member of $B$ is pivotal at $B$. For $e\notin B$, choose $d\notin B\cup\{e\}$, possible since $n-r=k-1\ge2$. Replace any member of $B$ other than $b$ by $d$. The resulting $r$-set loses but wins upon addition of $e$. Hence all components are relevant.

Failure cannot occur before rank $j$, since fewer than $j$ failures leave at least $r+1$ working components and at least one member of $J$. It must occur by rank $k$, when only $r-1$ components remain. For each $j\le i<k$, take an $(n-i)$-set $A$ disjoint from $J$. It loses, but $A\cup\{b\}$ wins. For $i=k$, take $B$ and remove $b$. Each of these transitions occurs with positive probability because every failure permutation is equally likely. This proves exact support.

Let $L$ be the number of successful $(r+1)$-sets. They are precisely the sets meeting $J$, so
$$
 L=\binom n{r+1}-\binom{n-j}{r+1}
 \ \ge\ \binom{n-1}{r}\ >\ n-r .
\tag{2}
$$
For the strict inequality put $m=n-r\ge2$. Then $\binom{n-1}{r}=\binom{r+m-1}{m-1}\ge\binom{m+1}{2}>m$.

The sole successful $r$-set is $B$. Given the number of failures, the surviving set is uniform at that size. Consequently
$$
 p_k=\frac{1}{\binom nr},\qquad p_{k-1}+p_k=\frac{L}{\binom n{r+1}},
 \qquad
 H_{k-1}=r+1-\frac{n-r}{L}>r=H_k .
\tag{3}
$$
This already disproves (9) for every prefix $[1,k]$ with $3\le k<n$. The dual system, successful on $A$ exactly when the original loses on $A^c$, reverses the signature by reversing the failure permutation. Thus $D_i^{\rm dual}=H_{n+1-i}$, disproving (10) for every suffix of length at least three with first rank greater than one.

The length bound is sharp. On $[1,2]$, $H_1=np_1$ counts singleton failures fatal to the full system. This number is at most $n-1$ since $p_2>0$, and $H_2=n-1$. A single supported rank is automatic. Duality gives the same conclusion for suffixes.

Next put $c=L-(n-r)>0$. Summing the probabilities of successful sets by size gives
$$
 R(u)=u^r(1-u)^{n-r}
       +Lu^{r+1}(1-u)^{n-r-1}+O(u^{r+2})
     =u^r(1+cu+O(u^2)).
$$
Therefore
$$
 \Phi(u)=ru^r\bigl(1+\tfrac{r+1}{r}cu+O(u^2)\bigr),
 \qquad
 \frac{u\Phi'(u)}{\Phi(u)}
   =r+\tfrac{r+1}{r}cu+O(u^2).
\tag{4}
$$
After cancellation the last function is analytic at zero with strictly positive derivative there, precluding (c)(i) for every $v$. This covers **every** pair $2<j<k<n-1$, proving the theorem. The conjectures concern whether hypotheses follow from support. These counterexamples do not contradict the conditional implications of Theorem 2.1.

**Why the same obstruction works.** In any coherent system with smallest successful set size $r<n$, let $M$ and $L$ count successful sets of sizes $r$ and $r+1$, respectively. Here $M>0$ and monotonicity gives $L>0$. Put $k=n-r+1$. Replacing the single successful $r$-set in the preceding counts by $M$ such sets gives
$$
 H_{k-1}-H_k=\frac{L-(n-r)M}{L},
 \qquad
 R(u)=M u^r+\bigl(L-(n-r)M\bigr)u^{r+1}+O(u^{r+2}).
$$
In particular, the right derivative at zero of the continuous extension of $u\Phi'/\Phi$ equals
$\frac{(r+1)L}{rM}(H_{k-1}-H_k)$. A drop at the final two scaled hazards therefore forces failure of (c)(i). It also gives the lifetime reversals below, with $c=L/M-(n-r)>0$.

## Explicit six-component witnesses

For $n=6$ the construction gives the following examples, each with all components relevant.

The examples are also in [Jorge Navarro’s catalogue](https://webs.um.es/jorgenav/miwiki/doku.php?id=coherent_systems). The entries are [four paths, row 237](https://webs.um.es/jorgenav/miwiki/lib/exe/fetch.php?media=sys6.pdf#page=36), [ten paths, row 1](https://webs.um.es/jorgenav/miwiki/lib/exe/fetch.php?media=sys6.pdf#page=2066) and [thirteen paths, row 350](https://webs.um.es/jorgenav/miwiki/lib/exe/fetch.php?media=sys6.pdf#page=3300). The calculations below apply the later conjectures to these signatures.

* With $B=\{1,2,3,4\}$ and $J=\{1\}$ the signature is $(1/6,23/30,1/15,0,0,0)$. The first three $H_i$ are $1,23/5,4$. The dual has the reversed signature and the last three $D_i$ are $4,23/5,1$.
* With $B=\{1,2,3\}$ and $J=\{1,4,5\}$ the signature is $(0,0,19/20,1/20,0,0)$. All sets of size at least four succeed, as does the single triple $B$. Hence $R(u)=u^3+12u^4-21u^5+9u^6$ and $u\Phi'/\Phi=3+16u+O(u^2)$. The bound $j>2$ on p. 170 admits this example. For three leading zeros, (1) with $n=7,j=4,k=5$ gives $(0,0,0,34/35,1/35,0,0)$.

There is also an issue in [Table 1, p. 160](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=5). With $n=4$, $B=\{1,2\}$, $J=\{1\}$ one obtains the listed vector $(1/4,7/12,1/6,0)$, for which the three defined $H_i$ equal $1,7/3,2$. The upward arrow there, and the downward arrow for its dual, fail by direct calculation. The examples for $n>5$ above are independent of this table.

## Failure of the actual lifetime comparisons

For every system (1), the same two component distributions violate both hazard-rate and likelihood-ratio preservation. In the preceding general case the factor $M$ cancels in both ratios. On $0<t<1$ set $u=1-t$ and prescribe survivals
$$
 S_Y(t)=u,\qquad S_X(t)=w=\frac{5u-u^3}{4}.
$$
Extend by $1$ to the left and $0$ to the right. These are continuous laws with positive densities in the interior. Both
$$
 \frac{f_X}{f_Y}=\frac{5-3u^2}{4},
 \qquad
 \frac{h_X}{h_Y}=\frac{5-3u^2}{5-u^2}
$$
are strictly increasing in $t$, with the second below $1$. Thus $X\ge_{\rm lr}Y$ and $X\ge_{\rm hr}Y$, including the extra hazard-ratio assumption of part (c). Take independent copies for each system. Let $E(u)=uR'(u)/R(u)=r+cu+O(u^2)$. As $t\uparrow1$,
$$
 \frac{h_{T_X}}{h_{T_Y}}
  =\frac{h_X}{h_Y}\frac{E(w)}{E(u)}
  =1+\frac{c}{4r}u+O(u^2)>1 ,
$$
so hazard-rate order fails. Moreover
$$
 \frac{f_{T_X}}{f_{T_Y}}
  =\frac{h_X}{h_Y}\frac{\Phi(w)}{\Phi(u)}
  =\left(\frac54\right)^r
    \left(1+\frac{(r+1)c}{4r}u+O(u^2)\right).
$$
This analytic ratio decreases in $t$ near $1$, violating likelihood-ratio order. For reversed hazards, $\widetilde h_Z=f_Z/F_Z$ and the larger lifetime in this order must have the larger reversed hazard. A component with lifetime $1-Z$ has reversed hazard $h_Z(1-t)$, and its dual system lifetime is $1-T_Z$ almost surely. Taking the ordered pair $(1-Y,1-X)$ therefore yields reversed-hazard order of the components and its failure for the dual systems.

For explicit rational witnesses let $a=31/32$ and $b=63/64$. In the six-component prefix example $h_{T_X}(a)/h_{T_Y}(a)=743534853991531/740828158068905>1$. For the dual system with reflected lifetimes, the reversed hazard ratio in the ordered direction at $1/32$ is its reciprocal, below one. In the six-component interior example the density ratio at $a$ exceeds $209/100$, while at $b$ it is below $205/100$. These follow by substituting in the two displayed ratios using $R(u)=u^4+3u^5-3u^6$ for the prefix and the polynomial above for the interior.

The standalone [exact check](verify.py) counts working sets and pivotal edges, recovers the polynomial independently from the signature, and enumerates every failure permutation through six components. It evaluates the rational comparisons using the mixture of order statistics.
