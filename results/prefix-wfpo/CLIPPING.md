# Algebraic proof of the clipped loss bound

The Lean modules `ApprovalClip`, `ApprovalClipFlow` and `ApprovalClipCert` prove the finite inequalities and the induction in [the thirteen-fifteenths argument](THIRTEEN.md). The main statement is `ApprovalBound.Clipped.common_gain`. It holds for a linearly ordered commutative ring with the order axioms used in Lean's `Init` library. The application takes the ring to be the reals.

## From the ranking to the hypotheses

* Write $t=v-1$ and $w=g(v)$ for each voter. The definition of the marginal function in the paper gives either
$$
 29t\le31,\qquad 28(15-13t)w=3(31-29t)
$$
or $29t\ge31$ and $w=0$. These cases agree at the boundary. The relation `Marginal` also requires $t\ge0$.
* For any set of voters, enumerate the members in any order to get a `Batch`. A voter of mass $\mu$ contributes $(\mu,\mu w,\mu tw,\mu(1+t))$. At a selection use the batch of newly represented voters. Its first and fourth entries are the mass $h$ added and the decrease $m$ in $M$, respectively.
* Use $p=1260P(M)$, $q=1260Q(e)$, $z=1/\max(1,M)$ and $\ell=\max(7z-4,0)$. Then $0\le\ell\le3$ and the paper's bound on the decrease in $P$ is $p-p'\ge 87\ell m$. These supply the reserve fields of `Charge`. The other fields express $a\ge0$, $r,h\ge0$, $r+h\le1$, $h\ge aM$, $M\ge1-r$ and the displayed definition of $z$. The relation `Credit` is precisely the formula for $q$ after clearing denominators. Initially
$$
 p+q\le609\log(7/4)+280/9<372,
$$
by the rational series estimate in the paper.
* The constructors of `Trace` accumulate the number of selections $j$, represented mass $r$, scaled number of score steps $e$, loss bound $X$, represented discount $d=\sum_{i\in V}\mu_i t_iw_i$, and the two reserves $p,q$. Use the coverage constructor for $r<jh$ and the score constructor otherwise. In fact the latter needs no comparison with the threshold.

## Conclusion and scope

The induction proves $ja\le(1+e)r$ and
$$
 1260X+1092d+p+q+1260e(1-r)-720r\le372.
$$
The unrepresented voters form a final batch with first entry $1-r$ and third entry $b=\sum_{i\notin V}\mu_i t_iw_i$. The theorem `prefix_loss` gives $15X\le13(1-d-b)$.

For a fractional challenger let $G$ be the minimum gain among the voters and let $H$ denote total score weight. The written argument gives $aH=1-d-b>0$ and $aHG\le X$. With those hypotheses `common_gain` concludes $15G\le13$.

This is partial Lean verification. The construction of the scores by optimization and minimax, the ranking and JR argument, the passage from the profile to the step and batch data, the integral bounds providing the reserve data and the weighted comparison with fractional challengers remain in the written proof. The later estimates of $2/3$, $5/8$ and $3/5$ use different potentials and are outside these modules.
