# Denominator two

Continue from the [lattice reduction](LATTICE.md) with $d=2$. Then $A=(1,1,1)$, $P_i=Q_i$ and $M_i=P_j+P_k$ for the other two indices $j,k$. We use $P_i$ for the basis rows below. A profile with basis coordinates $(p,q,s)$ has real score $(p+q+s)/2$. Thus its total is at most zero or at least two.

The nonnegative columns $C_i$ are totally ordered coordinatewise. Indeed $C_i-C_j$ is integral and the sign test applies with $t=1$. As $C_i\equiv w$ modulo the integer lattice, each $w+C_i$ is integral. Also $P_j\cdot C_i=1/2-\delta_{ij}$.

## Which candidates can fail?

The three integer candidates are $U_i=w+C_i$, with $P_j\cdot U_i=1-\delta_{ij}$. For each candidate use quota one in translated coordinates. We show every loser meets the quota condition for all three, and any two failed candidates must have a common pattern.

Each $P_i$ is outside the box. Two cannot escape through the same coordinate in the same direction since $P_i+P_j$ is in the box and zero is in the box. They cannot escape in opposite directions either, since then adding the third row to each would require opposite signs for the same coordinate. Thus they escape through distinct coordinates. Permute and reverse physical axes for the box calculation so each escapes above its corresponding upper endpoint. Since each pair sum is in the box, the basis rows now have the form
$$
 P=\begin{pmatrix} A&-a&-e\\-b&B&-f\\-c&-d&C\end{pmatrix},
$$
where the nine letters denote positive integers (local notation independent of the earlier objective and box). All principal two-by-two minors are positive, since for instance
$\det P=C(AB-ab)-Adf-Bce-acf-bde=\pm1$.
Write the first two upper endpoints as $A-\alpha,B-\beta$. Then
$0<\alpha\le\min(b,c)$ and $0<\beta\le\min(a,d)$ by the pair sums.

A losing violation of some candidate means the two coefficients other than its index have positive sum. Both must be positive, because a positive coefficient with both others nonpositive would escape its axis. A winning violation means the coefficient at its index is at least two and the other two sum to at most zero. Again one of the others must be positive. Thus in either case after simultaneous relabeling the coefficients take the form $(p,q,-r)$ with $p,q,r\ge1$. The losing case has $r\ge p+q$. In the winning case take the failing index first, so $p\ge2$ and $r\ge q$. The upper bounds give
$$
 A(p-1)\le bq-cr-\alpha,\qquad B(q-1)\le ap-dr-\beta. \tag{1}
$$

The forbidden gap point $(1,1,-1)$ in basis coordinates has physical coordinates $(A-b+c,B-a+d,-e-f-C)$. It satisfies all lower bounds by the pair sums and the given profile, and the third upper bound by zero. Thus either $b-c<\alpha$ or $a-d<\beta$.

If $b-c<\alpha$ and $r\ge q$, then (1) gives $b>c$, $b-c<b/2$ and
$$
 A(p-1)<(b-c)(q-1)\le b(q-1)/2,\qquad B(q-1)<ap.
$$
Hence $p-1<p/2$ by $AB>ab$, forcing $p=1$. Symmetrically if $a-d<\beta$ and $r\ge p$, then $q=1$.

For a losing violation assume the first exclusion, by symmetry. Then $p=1$. Take $q'=\lceil\alpha/(b-c)\rceil\le q$ by (1). The gap point $(1,q',-q')$ now fits. Its first coordinate $A-(b-c)q'$ lies between $-b-c$ and $A-\alpha$, its second $(B+d)q'-a$ lies above $-a-d$ and at most the given profile's second coordinate, and its third is between the given third coordinate and zero. This contradiction excludes all losing violations.

For a winning violation the first exclusion is impossible since $p\ge2$. If $r\ge p$ the second exclusion forces $q=1$, contradicting $p+q-r\ge2$. Therefore $p>r\ge q$. Substitution into (1) gives
$$
 b>A+c,\qquad d<B+a.
$$
For the second inequality use $p<1+bq/A$, whence $dr<ap-B(q-1)<a+B$ by $ab<AB$. Thus the first axis has an off-diagonal magnitude in row two exceeding the diagonal plus the other magnitude, while axis two cannot have such a magnitude in row three. Nor can axis two have it in row one, since $b>A$ implies $a<B$. If the third axis also gave a winning violation, its corresponding large magnitude would have to be in row two (a large magnitude in row one would forbid $b>A+c$ by the same argument).

In particular at least one candidate succeeds. In the event of two failures we can label them 1 and 3, with $b>A+c$ and $f>C+e$.

## Integer optimality

Return to the original physical axes for all comparisons of weights. Put $K_i=w-C_i=C_j+C_k$, so $P_j\cdot K_i=\delta_{ij}$ for all $j$. These are nonnegative integer vectors.

Every feasible integer weight vector $z$ satisfies
$$
 z=w+s_1C_1+s_2C_2+s_3C_3,\qquad s_i=M_i\cdot z-1\in\mathbb Z_{\ge0}.
$$
The sum of the $s_i$ is odd since $\sum M_i=2\sum P_i$. If any $s_i>0$ has a successful $U_i$, then $z\ge U_i$ coordinatewise. If just one index has positive slack and its candidate fails, a violating winner $X$ has $X\cdot C_i\le-X\cdot w<0$, so $X\cdot z\le0$, impossible since zero loses. Thus when at most one candidate fails, the least successful one in the above column order is a simultaneous integer minimum.

It remains to handle the case of two failures as labeled above. For every profile with basis coordinates $(p,q,s)$ we have
$$
 q\ge0\text{ for winners},\qquad q\le0\text{ for losers}.
$$
Indeed if a winner had $q<0$, using the box axes above gives $Ap<cs$ and $Cs<ep$ since $b>A$ and $f>C$. Since $p+s>0$ these force both positive and contradict $AC>ce$. If a loser had $q>0$, the already proved losing bounds for $U_1,U_3$ imply $p,s\le-q$, violating the second upper bound. At $q=0$ a winner has $p,s\ge1$, since otherwise one positive coefficient occurs with the others nonpositive.

For $i=1,3$ let $k_i$ be the least nonnegative integer making $V_i=U_i+k_iK_2$ successful at translated quota one. These exist by the preceding sign bounds, the losing inequalities, and finiteness. Every feasible $z$ with $s_2=0$ has either $s_1>s_3$ or the reverse by odd parity. Suppose $s_1>s_3$. Then $U_1+s_3K_2$ is successful. Otherwise a violating winner $X$ would also violate $U_1$ since $q\ge0$, giving $X\cdot C_1<0$. But
$$
 z=U_1+s_3K_2+(s_1-s_3-1)C_1
$$
would give $X\cdot z\le0$. Hence $z\ge V_1$. The reverse case gives $z\ge V_3$.

Finally the three successful vectors $U_2,V_1,V_3$ are totally ordered. For $V_1,V_3$ this follows from the order on $C_1,C_3$ and $K_2=C_1+C_3$. To compare $U_2$ with $V_1$ consider
$$
 H=U_2-V_1=K_1-(k_1+1)K_2.
$$
The reversals of physical axes used above are either all present or all absent. Indeed the displayed signed matrix $P$ has strictly positive cofactors by its positive principal minors and negative off-diagonals, so every entry of the inverse has the same sign. The original inverse has nonnegative columns $K_i$, and the physical axis changes only permute and negate rows of that inverse. Thus it suffices to exclude mixed signs for $H$ in the box axes. There $P_1\cdot H=1$, $P_3\cdot H=0$, giving
$$
 CH_3=cH_1+dH_2,\qquad (AC-ec)H_1-(aC+ed)H_2=C.
$$
Mixed signs require $H_1,H_2$ strictly opposite. But $AC-ec>0$ and $aC+ed>C$, so neither orientation is possible for integers. The argument for $V_3$ is symmetric.

The least of the three vectors is therefore below every feasible integer representation. Each candidate used in this proof has at least one $M_i$ scoring one, so the losing origin forces its quota to be one. Undoing translation and any initial duality preserves quota uniqueness and the weight comparisons. This completes the proof.
