# Equality under positive correlation of inclusion events

**Answer.** For general nonnegative increasing objectives, condition 1 of [Theorem 2](PROOF.md) is necessary at $C=3M/4$. The proof there using the positive probabilities of the full and empty outputs applies verbatim to $C$. Condition 2 can fail. A five-coordinate example has unrestricted optimum $2$, nonlinear optimum $3/2$, and a law satisfying even every marginal-product lower bound with value $49/32$.

For **monotone submodular** objectives, the equivalence **does hold**. In fact it suffices that the reduced objective be bounded above by the sum of its singleton values on each nonempty set. The proof splits a small amount of mass into singleton atoms before moving toward a pairwise optimizer.

## Definitions and certificate

Let $N$ be finite, $f:2^N\to[0,\infty)$ monotone, and fix marginals $p_i$. For a law $L$ of a random subset $X$, put $R_L(A)=\Pr_L(A\subseteq X)$. Let $M>0$ be the unrestricted maximum of $\mathbb E_L f$ with these marginals. Let $P,Q,C$ denote the maxima with the respective additional requirements
$$
\begin{array}{ll}
P: & R_L(\{i,j\})\ge p_i p_j\quad(i\ne j),\\
Q: & R_L(A)\ge \prod_{i\in A}p_i\quad(A\subseteq N),\\
C: & R_L(A\cup B)\ge R_L(A)R_L(B)\quad(A,B\subseteq N).
\end{array}
$$
These maxima exist by compactness and feasibility of independence. Iteration gives $C\le Q\le P\le M$. Fix deterministic coordinates at their forced values and restrict the function accordingly. This leaves all programs unchanged since inclusion events either vanish or reduce to events on the remaining set. Write $F=f(N)$, $H=\{h:p_h=1/2\}$ after reduction.

The two conditions under consideration are

1. A law with the given marginals is supported on sets of value $F$.
2. There exist nonnegative $b_h,w_{hi}$, indexed by $h\in H$ and $i\ne h$ with $p_i\le1/2$ for the weights, such that
   $$
   \sum_h b_h=F,\qquad \sum_i p_i w_{hi}=b_h/2,\qquad
   f(X)\le\sum_h\left[b_h x_h+(1-x_h)\sum_i w_{hi}x_i\right]
   \quad(X\subseteq N),
   \tag{1}
   $$
   where $x_i=\mathbf1_{\{i\in X\}}$ and unspecified weights are zero.

Condition 1 gives $M=F$. Condition 2 gives $P\le3F/4$ by taking expectations and using $\mathbb E[(1-x_h)x_i]\le p_i/2$. The coupling below gives $C\ge3M/4$, proving sufficiency.

## A counterexample for monotone functions

Take three half marginals $h,j,k$ and two quarter marginals $i,a$. Use strings for sets and letters for their zero-one indicators in formulas. Set
$$
 f(X)=\max\left\{ k,\ \tfrac32 hi,\ 2ik,\ 2ja,\ 2hk,\ 2hj\right\}.
$$
This function is nonnegative, monotone and bounded by $2$. The uniform law $S$ on $ik,ja,hk,hj$ has the required marginals and value $2$ everywhere. Thus $M=F=2$ and condition 1 holds.

For the nonlinear upper bound use
$$
 g=h+(1-h)a+\max(j,k)+\tfrac12 i+(\tfrac12-h)ik.
$$
The last two terms together are nonnegative. If $ik=1$, they sum to $1-h$, and $\max(j,k)=1$, giving $g=2+(1-h)a\ge2$. Each of $ja,hk,hj$ forces the first two components $h+(1-h)a$ and $\max(j,k)$ to equal one. If $hi=1$ and $k=0$, then $g\ge 3/2$. Also $g\ge k$. Hence $g\ge f$. Every law feasible for $C$ satisfies
$$
 R(ha)\ge1/8,\qquad R(jk)\ge1/4,\qquad R(hik)\ge\tfrac12 R(ik).
$$
Consequently
$$
 \mathbb E f\le \mathbb E g
 \le (\tfrac12+\tfrac14-\tfrac18)+(1-\tfrac14)+\tfrac18
 =\tfrac32 .
$$
The bound on $R(hik)$ uses the **actual** probability of $ik$ in the law being bounded.

For attainment, take the law $T$ with the following masses in sixteenths.

| Sets | Mass per set, in units of $1/16$ |
|---|---:|
| $\varnothing$ | 4 |
| $ik,ja,hk,hj$ | 2 |
| $hjk,hjki,hjka,hjkia$ | 1 |

This has the prescribed marginals and every nonempty atom has value $2$. To verify the nonlinear inequalities, ignore empty index sets, which give identities. If both index sets meet $\{i,a\}$, their probabilities are at most $1/4$ each, and the full atom has mass $1/16$. If neither does, their probabilities are at most $1/2$ each and $R_T(hjk)=1/4$. If just one meets $\{i,a\}$ in a single element, their product is at most $1/8$, and the event requiring that element together with $hjk$ has probability $1/8$. If that one contains both $i,a$, its event already forces the full set. Thus $C=3/2=3M/4$.

Subtract one sixteenth from each atom on the left and add one sixteenth to each atom on the right.
$$
 \{hjki,\ ik,\ \varnothing\}\quad\longrightarrow\quad\{hi,\ jik,\ k\}.
$$
Call the new law $V$. The coordinate counts agree. Only the pair counts for $hj,hk,ik$ decrease, from $6,6,4$ to $5,5,3$, respectively, above the required $4,4,2$. All other pairs retain their counts. In fact $V$ is feasible for $Q$ since every set of size at least three except $hjk$ has marginal product at most $1/16$, the full atom remains, and $R_V(hjk)=3/16\ge1/8$. Yet
$$
 \mathbb E_V f=\tfrac32+\frac{(3/2+2+1)-(2+2+0)}{16}
 =\tfrac{49}{32}>\tfrac{3M}{4}.
$$
This contradicts the consequence of (1), ruling out condition 2. The nonlinear obstruction is explicit. Under $T$, the $ik$ event coincides with $i$, and $R_T(hik)=R_T(ik)/2$. Under $V$, $R_V(hik)=1/16<3/32=R_V(ik)/2$. The slack is negative even along every positive step of this mixture because the marginal of $h$ stays fixed.

The example violates subadditivity since $f(i)+f(k)=1<2=f(ik)$. It does not settle the submodular case by itself. The value $49/32$ is a witness, with no claim that it is optimal or that five coordinates are minimal.

## Transfer to the pairwise problem under a bound by singleton values

Suppose after deterministic reduction that
$$
 f(Y)\le \sum_{i\in Y} f(\{i\})\quad\text{for every nonempty }Y. \tag{2}
$$
This holds for subadditive objectives, in particular for nonnegative submodular ones by iterating the submodular inequality on disjoint sets. Restriction at the deterministic coordinates preserves submodularity. We prove
$$
 C=3M/4\quad\Longleftrightarrow\quad P=3M/4.
$$
If no coordinates remain, all optima equal $M>0$. Otherwise every remaining marginal is interior.

### Coupling and tight constraints

Start afresh with a maximizing input $S$ for $M$. Put $c=3/4$, $d=1/4$, $a(t)=dt/(1-t)$ for $0\le t<c$. Independently draw $U$ uniformly on $(0,1)$. For $p_i<c$, include $i$ in the output $T$ when $U\le a(p_i)$ or when $U\le c$ and $i\in S$. For $p_i\ge c$, include it when $U\le p_i$. The first rule has inclusion probability $cp_i+(1-p_i)a(p_i)=p_i$. On $U\le c$, $T\supseteq S$, so $\mathbb E f(T)\ge cM$.

Take nonempty $A,B$ and choose $i\in A,\ h\in B$ of minimum marginal in each, ordering the two sets so $p=p_i\le q=p_h$. Write $J_A=\{A\subseteq T\}$, and similarly for $B$. Each nonempty inclusion event has positive probability by the full atom for small $U$, and probability less than one. If $q\ge c$, $J_A$ implies $J_B$ since inclusion of $i$ requires $U\le q$. This gives strict slack.

For $q<c$, $J_B$ holds through $U=a(q)$. For $E=\{i\in T\}\setminus J_A$, its conditional probability given $U=u$ is nondecreasing on $(0,c)$. It vanishes through $a(p)$, and thereafter $i$ must be present in the input while the other output memberships can only be lost as $u$ increases. Past $c$, $E$ is impossible. Comparing the average on the initial interval to the full average gives
$$
 \Pr(E,U\le a(q))\le \frac{a(q)}c\Pr(E),\qquad
 \frac{a(q)}c<\frac{d}{1-q}.
$$
As $\Pr(i\in T,U\le a(q))=a(p)+p(a(q)-a(p))=pd/(1-q)$, subtraction yields
$$
 \Pr(J_A\cap J_B)
 \ge\Pr(J_A,U\le a(q))
 \ge \frac{d}{1-q}\Pr(J_A)
 \ge q\Pr(J_A)
 \ge\Pr(J_A)\Pr(J_B).
$$
Here $q(1-q)\le1/4$. This proves $C\ge3M/4$ without (2).

At equality in this chain, $\Pr(E)=0$, $q=1/2$, and $\Pr(J_B)=q$. Thus on the output law, $J_A$ coincides almost surely with inclusion of $i$, and $J_B$ with inclusion of $h$. These are distinct coordinates because a nonconstant event cannot be independent of itself. Their output joint probability is $pq$. Directly splitting at $a(p),a(q),c$ gives
$$
 R_T(ih)=\frac{pd}{1-q}+(c-a(q))\Pr(i,h\in S).
$$
It follows that $i,h$ never co-occur in the input. These arguments also classify all tight singleton pairs, independently of the objective.

### A marginal-preserving perturbation

Assume $C=3M/4$, so $T$ is optimal for $C$. Let $G=\{i:p_i\ge c\}$ and $Y=S\cup G$. On an interval just below $c$, the output is exactly $Y$, since all finitely many low thresholds are strictly below $c$. Hence every atom of $Y$ is an atom of $T$. Also $\varnothing$ has positive output mass for $U$ sufficiently close to one.

For **each** tight nonempty pair $A,B$ of index sets, use the preceding classification on this interval. As $i,h\notin G$, we get
$$
 \Pr(A\subseteq Y)=p,\qquad \Pr(B\subseteq Y)=q,\qquad
 \Pr(A\cup B\subseteq Y)=0. \tag{3}
$$
These are statements about the original coupling only.

Write $\delta_Z$ for a unit mass at $Z$. Use the same signed direction for all constraints.
$$
 D=\mathbb E_Y\!\left[\sum_{i\in Y}\delta_{\{i\}}-\delta_Y-(|Y|-1)\delta_\varnothing\right],
 \qquad L_\epsilon=\mathcal L(T)+\epsilon D.
$$
The bracket vanishes for $|Y|\le1$. It has mass and all marginals zero, and its negative part uses only atoms of $T$. Thus $L_\epsilon$ is a law with the prescribed marginals for sufficiently small $\epsilon>0$. The objective does not decrease by (2) and nonnegativity, since the bracket contributes
$\sum_{i\in Y} f(\{i\})-f(Y)-(|Y|-1)f(\varnothing)$
and $f(\varnothing)=0$ at equality. Indeed the nonnegative variable $f(T)-\mathbf1_{\{U\le c\}}f(S)$ has expectation zero, and the empty output occurs above $c$.

For every $Z$ of size at least two the exact change is
$$
 R_{L_\epsilon}(Z)-R_T(Z)=-\epsilon\Pr(Z\subseteq Y).
$$
By (3) the union probability stays fixed for every tight constraint with nonempty sides. In such a constraint, when at least one side has size at least two, its probability strictly decreases while the other stays fixed or decreases. Both remain positive for sufficiently small $\epsilon$, so the new product is strictly smaller. Previously tight singleton pairs stay tight. All previously strict inequalities stay strict by continuity and finiteness. Constraints with an empty side are identities. This calculation accounts for both factors in the nonlinear constraint.

Fix such an $\epsilon$. The new law is optimal for $C$ and every nontrivial constraint except possibly singleton pairs now has strict slack. If $P>C$, mixing a sufficiently small positive amount of a $P$-optimizer into this law preserves those strict inequalities by continuity, preserves pair feasibility by linearity at fixed marginals, and increases the objective. This contradicts optimality. Hence $P=C=3M/4$. The reverse implication follows from $3M/4\le C\le P$.

Theorem 2 of the [pairwise result](PROOF.md) now supplies the certificate. The five-coordinate example shows why the restriction on the objective matters.

## Exact check

The accompanying [checker](equality.py) verifies the pointwise bounds, monotonicity, the three laws and their values, all $32^2$ nonlinear constraints on the attaining law, all 32 marginal-product inequalities on the improved law and the indicated failed nonlinear inequality.
