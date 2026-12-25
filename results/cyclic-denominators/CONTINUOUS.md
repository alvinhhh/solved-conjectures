# Exponential arithmetic complexity on the circle

[Main page](README.md) · [Finite pattern](PROOF.md) · [Explicit constant](TEMPLATE.md) · [Exact checks](verify.py)

**Theorem.** Fix $0<\eta<1/2$. There is a constant $C_\eta$ with the following property. For every $N\ge8$, $q\ge C_\eta N$ and every integer $F$ with $\eta q\le F\le(1-\eta)q$, there is a continuous piecewise linear extreme function for the one-row infinite group problem with right side $F/q$, breakpoints on the $1/q$ grid and arithmetic complexity at least $2^{N-3}$.

In particular this holds along all admissible grids for each fixed rational right side in $(0,1)$. For a choice of right side within $2/q$ of $1/2$, the separate [explicit placement](TEMPLATE.md) gives the constant $30{,}720{,}000$. Together with [Köppe and Zhou, Corollary 2.7](https://arxiv.org/pdf/1506.00017#page=18), this gives $\log d_{\rm ext}(q,F)=\Theta_\eta(q)$ uniformly for $\eta\le F/q\le 1-\eta$ as $q$ tends to infinity. Here $F$ denotes the integer numerator on this grid, even when $F/q$ is reducible. No claim of a sharp base is needed.

## Why coverage matters

The interpolant of a finite vertex can have nontrivial continuous perturbations between grid points. We build a trial function whose additive triangles and edges cover the whole grid. We then preserve all its tight grid triples while choosing a vertex with the desired small positive increment difference. By [Köppe and Zhou, Theorem 3.2](https://arxiv.org/pdf/1506.00017#page=24), the resulting interpolant is extreme. We use the following two consequences of additivity throughout.

* In a two-dimensional triangle where $x+y+z=F$ and the heights sum to 60 identically, each of the three projected intervals is covered. For a possible decomposition of the function, the interval lemma forces the two summands to be affine on those intervals.
* Along an additive edge with one coordinate fixed, coverage transfers from either nonconstant projection to the other. Indeed each summand must satisfy the same equality, which expresses either piece as a constant minus the reflected other piece.

The reflection $x\mapsto F-x$ also transfers coverage, using the zero coordinate. These tests apply to every unit subinterval of a covered interval. All the triangles and edges used for coverage have integer vertices and follow the grid lines or their sum diagonals.

Work on $\mathbb R/q\mathbb Z$ in grid units. Write $G=60g$ for the height, so a tight triple has sum 60. Fix $N\ge8$, $M=2^{N+6}$ and $c=(2,3,4,5,6,3)$. Write a word $a$ on integer indices $[-12,6N+6]$ as
$$
a_i=\begin{cases}
0&i<0,\\
c_r2^n&i=6n+r,\quad 0\le i\le 6N,\quad0\le r<6,\\
M&i>6N.
\end{cases}
$$
Thus the geometric part ends with an extra entry of type A. Write $h_t=\min_{i+j=t}(a_i+a_j)$ for $-24\le t\le12N+12$.

## Geometry of the bands

Choose $w=\lfloor q/6\rfloor+2$, so $b=6w-q$ is between 7 and 12. Centers $p,x_0,\ldots,x_5$ and the distinguished element $F$ are integer grid points. For $0\le r<6$ put $I_r=\{n: -12\le r+6n\le6N+6\}$. Each of the following lists for a fixed residue forms one consecutive band, with linear interpolation between listed points. The sign of the stride is important.

* $P_i=p+iw$ has value $20+a_i/M$. Each of its six bands has stride $b$.
* $R_t=F-2p-tw$ has value $20-h_t/M$. Each of its six bands has stride $-b$.
* A copy $X_{r,n}=x_r+nb$, $n\in I_r$, has the same value as $P_{r+6n}$.
* A band $Y_{r,m}=F-p-rw-x_r-mb$, $m\in I_r+I_r$, has value
$$
20-M^{-1}\min_{n+n'=m}(a_{r+6n}+a_{r+6n'}),\qquad n,n'\in I_r.
$$

All band values are in $[18,21]$, the slopes have absolute value at most $2/b<1$, and the endpoints are integers. On the left and right of each input word there are respectively two zeros and one $M$. Both output words begin with zero and end with $2M$ in the unnormalized minimum. In the main output, this follows from the first six and last six sums. The remaining portions will use slopes of absolute value one and a few horizontal steps.

The only designated band triple types are $P,P,R$ and $P,X,Y$ with the matching labels. The continuous inequalities for such a triple whose coordinates sum to $F$ are valid within these bands. Indeed before interpolation at $P_i,P_j$ one has $t=i+j$ on the appropriate $R$ band. Similarly $m=n+n'$ on a copy output. On a product of two input steps, the output grid cuts the square along a diagonal. The slack is affine on each of the two resulting triangles, and is nonnegative at their corners. The entire output range of every input pair is included, even if a different input pair extends the $R$ band farther.

## Coverage of every band interval

Use the additive criterion $f(x)+f(y)+f(z)=60$ for $x+y+z=F$. A triangle of equality with all three interval projections of positive length directly covers those projections. Equality along the edge obtained by fixing one coordinate propagates coverage from either of the other two projections to the remaining one. Both facts follow by applying the interval lemma and then the edge equality to any hypothetical decomposition into two minimal functions. Length-$b$ steps contain $b$ unit grid intervals.

For each $r$ the word $n\mapsto a_{r+6n}$ is convex. Its first increments are $0,c_r,c_r$ and the subsequent doubling terminates in a larger final jump to $M$. Convexity makes the balanced split a minimizing pair for the sum of the two copies. On a step $n\to n+1$ in both copies, the balanced splits of $2n,2n+1,2n+2$ give equality at all four corners of the square. Thus every $P,X,Y$ interval is directly covered.

For $R$ it remains to verify that for each $-24\le t\le12N+6$ some $i,j$ with $i+j=t$ satisfy
$$
h_t=a_i+a_j,\qquad h_{t+6}=a_{i+6}+a_j.
$$
Holding $P_j$ fixed then transfers coverage from a $P$ step to the $R$ step. The following tables supply a short certificate. Write $t=12n+d$ with $0\le d<12$.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h_t/2^n$, $1\le n\le N-1$ | 4 | 5 | 11/2 | 6 | 9/2 | 5 | 6 | 7 | 8 | 9 | 6 | 7 |
| $i-6n$, $1\le n\le N-2$ | 0 | −4 | −3 | −2 | −1 | 0 | 0 | 1 | 5 | −2 | 5 | 5 |
| $i-6n$, $n=N-1$ | 0 | −4 | −3 | −2 | −1 | 0 | 0 | 2 | 3 | 4 | 5 | 6 |

For the lower bound in the first row, extend the unpadded geometric word to all integer subscripts. With $i=6n+u$ and $j=6n+d-u$, divide by $2^n$. A normalized index at least 18 contributes at least 16, so one only checks $d-17\le u\le17$. An actual $M$ is also too large. If one index is negative, the other is at least $12n+d+1$. If this is still in the geometric part, its contribution divided by $2^n$ is at least $2^n$ times the $d$th entry of $(3,3,3,3,3,4,6,6,6,6,6,8)$, by taking the minimum on the corresponding suffix starting at $d+1$. This suffices even at $n=1$. The exhibited pairs attain the bounds.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h_t$, $n=-2$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $i-6n$, $n=-2$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $h_t$, $n=-1$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| $i-6n$, $n=-1$ | −5 | −4 | −3 | −2 | −1 | 0 | 1 | 5 | 5 | 5 | 5 | 6 |
| $h_t$, $n=0$ | 3 | 3 | 3 | 3 | 3 | 4 | 6 | 6 | 6 | 6 | 6 | 7 |
| $i-6n$, $n=0$ | −5 | 5 | 5 | 5 | −1 | −1 | 0 | −4 | −3 | −2 | −1 | 5 |

These initial minima are computed over $-12\le i\le t+12\le23$. At the other end $h_{12N}=4\cdot2^N$ by the same interior check. For $t=12N+d$, $1\le d\le6$, at least one $M$ is required and the cheapest other index is in $[6N+d-6,6N]$. Its value is $3\cdot2^{N-1}$ for $1\le d\le5$ and $2\cdot2^N$ for $d=6$. Higher sums require two $M$ entries. For the step from $t$ to $t+6$ take $i=6N$ for $d=0,6$ and $i=6N-1$ for $1\le d\le5$. This proves the coverage statement, including the two joins.

## The origin and the symmetry axes

Prescribe $G(j)=|j|$ on $[-30,30]$, and reflect the origin interval and each ordinary band using $G(F-x)=60-G(x)$. We explain below how to keep all these neighborhoods disjoint. The reflection has two fixed points, with lifts $(F+jq)/2$, $j=0,1$. When a fixed point is integral, prescribe height 30 there. Otherwise let
$$
 y=(F+jq-1)/2,\qquad v=(F-jq+1-2k)/4
$$
where $k$ is the unique member of $\{1,2\}$ making $v$ integral. Then $y+2v\equiv F-k\pmod q$. Give $v,v+1$ height 15 and add the reflected interval. At $y-1,y,y+1,y+2$ put the heights
$$
 \begin{cases}
 29,30,30,31 & k=2,\\
 31,30,30,29 & k=1 .
 \end{cases}
$$
In the box $[y,y+1]\times[v,v+1]^2$ the slice of coordinate sum $F$ has offset sum $k$. This is an additive unit triangle covering both flat intervals. In addition the complement $F-x-x'$ of any $x,x'\in[v,v+1]$ lies in $[y+k-2,y+k]$, throughout which the height is at least 30.

## Separating the bands

First divide positions by $q$, on a circle of length one. Fix a possible limiting right side $f\in[\eta,1-\eta]$. Choose $a,e_0,\ldots,e_5$ in $(0,1)$ successively outside the rational span of $1,f$ and all the earlier choices. Use the centers
$$
 A_r=a+r/6,\qquad B_r=f-2a-r/6,\qquad E_r=e_r,\qquad D_r=f-a-r/6-e_r.
$$
They represent the $P,R,X,Y$ bands, respectively. Include their reflections under $x\mapsto f-x$, the origin and its image, and both axes $f/2,(f+1)/2$. Also include $V_j=(f-j)/4$ and its reflection for each axis requiring a height-15 interval.

These centers are distinct. For the centers involving independent parameters, compare the coefficients of $a,e_r$ and then the sixths. For the remaining ones, $V_0=f/4$ is strictly between zero and $f/2$, while the representative $V_1=(f+3)/4$ is strictly between $(f+1)/2$ and one. Their images are the midpoints of the other two half-arcs.

Among triples with repetition of low centers $A,B,E,D,V$, the only sums congruent to $f$ are
$$
 A_r+A_s+B_{(r+s)\bmod6},\qquad A_r+E_r+D_r.
$$
In fact an identity forces $\#E_r=\#D_r$ for each $r$ and $\#A=2\#B+\#D$. The number of non-$V$ terms is therefore a multiple of three. Three $V$ terms miss the target since $0<f+j_1+j_2+j_3<4$. For three ordinary terms, the parameters and sixths give exactly the asserted list.

For the actual grid choose $p,x_r$ nearest to $qa,qe_r$ and use the given $F$. In center formulas replace $f$ by $F/q$. Each ordinary band lies within $O(N+1)$ grid units of its center scaled by $q$, since $|w-q/6|\le2$. All other intervals have bounded width. The separation also allows the following finitely many parity corrections, specified before choosing a final lower bound on $q/N$.

When **both** axes are half-integral, reserve the location $W=f/2+1/4$ and its reflection. Keep all ordinary centers, low auxiliary centers and their reflections away from these two locations. This is automatic for centers with independent parameters. For the height-15 intervals it follows by substituting $V_j=(f-j)/4$ and $0<f<1$. The axes are each a quarter turn away from $W$. The location $W$ can coincide with $f$ when $f=1/2$. This coincidence is allowed, as is that of its reflection with the origin.

## Filling the gaps

Take gap endpoints in $[30,q-30]$. The neighborhoods of $0$ and $F$ are already filled, so no gap crosses either point. In particular a single lift $t\mapsto F-t+mq$, $m\in\{0,1\}$, works throughout each gap. Use the endpoint parity $G(t)-t\bmod2$. Unit steps of slope $+1$ or $-1$ preserve parity. Reflection with lift $F-t+m q$ changes it by the same $F+m q$ modulo two at both ends, so the test of whether the endpoints match is reflection invariant. The axis prescriptions cut every invariant gap. All unfilled gaps thus occur in pairs.

If the original endpoint parities in a gap differ, choose one representative of its pair and insert a flat interval $[u,u+1]$ of height 20 inside it. Also insert $[z,z+2]$ of height 20, possibly in another gap, where
$$
 u+2z\equiv F-k\pmod q,\qquad k\in\{2,3\}.
$$
Add both reflected copies. Only the length-one interval flips parity. The box $[u,u+1]\times[z,z+2]^2$ contains additive triangles covering all three unit intervals. For $k=2$ use the unit cube at offset zero and the unit cube with one of the $z$ coordinates shifted by one. For $k=3$ reverse all three intervals.

To carry this out simultaneously, choose the normalized center $U$ of each length-one insertion freely inside the selected gap, maintaining independence over the rational span of all previously chosen parameters and $1,f$. Use $Z=(f-U+j)/2$ for a fixed branch $j\in\{0,1\}$ modulo one. The new centers and their reflections are distinct and avoid all earlier centers, including the two reserved locations when present. In a triple containing these new low centers, vanishing of the coefficient of $U$ requires one $U$ and two $Z$ terms. Thus the only additional triple identities are the ones just prescribed.

Freeze the resulting cyclic order. Transport parity from the left of every original gap, flipping exactly at each length-one insertion. At its far end the parity agrees by construction. This determines the requisite starting parities at $u,z$, taking account of the wrap for reflected gaps. Choose $u$ near $qU$ with the required parity and choose $k=2$ or 3 to make $F-u-k+jq$ even. Then $z=(F-u-k+jq)/2$ is an integer. Adjusting $u$ by two changes the parity of $z$ while retaining the parity of $u$ and the same $k$. Take the representative of $z$ in $(0,q)$ by adding an even integer to the chosen branch index $j$ if necessary. This change is fixed near the chosen centers, so the shift by two in $u$ still changes $z$ by one. The required adjustments are bounded in grid units.

For clarity, the uniformity of the separation argument uses only finitely many intervals. At fixed $f$ there are finitely many choices of which axes require a short flat interval, which gaps need a parity change, and which representative of each pair is used. For each choice, every required separation of distinct centers and every nonidentity among triples has positive circular distance. By continuity the same strict separations, with a positive margin, hold for $F/q$ in a neighborhood of $f$. The order and reflection pairing persist, using local lifts of positions around the circle. Take the least margin over the finite choices at $f$, and a finite subcover of $[\eta,1-\eta]$. Taking $q\ge C_\eta N$ with a sufficiently large constant now ensures that different neighborhoods have gaps of at least 200 grid steps. Every unintended triple misses $F$ even allowing each band its full width plus 60 grid steps. This argument also ensures that the chosen $U$ is inside its designated gap and all bounded rounding adjustments preserve the order.

In each remaining gap move from both ends toward 30 by unit steps until reaching 30. The remaining length is even. Use the increasing half-circle from $F/2$ to $(F+q)/2$, which contains $F$, to choose one gap of each reflected pair. Fill the remaining portion there by alternating 30 and 31. Reflect to get the alternating heights 30 and 29 on the other half-circle. This gives a symmetric, continuous, 1-Lipschitz function with values in $[0,60]$, affine on the unit grid.

## Verification on the whole circle

Suppose $x+y+z=F$ modulo $q$. If one coordinate is in the origin interval, the inequality follows from $|t|+G(x)-G(x+t)\ge0$. Otherwise all three values are at least 15. Values below 29 occur only in the low ordinary bands, in the height-15 or switch intervals, or on the ramps leading out of these regions. Since $29+15+18>60$, a value at least 29 suffices unless the other two values are both below 18. In this exceptional case both come from height-15 intervals and their ramps.

For two points near the **same** height-15 interval project both into it. Their heights are 15 plus their projection distances. The new complementary point has value at least 30 by the axis construction. Its value before projection can be smaller by at most the two distances combined. If the points instead come from **different** height-15 intervals, the complement is near
$$
 F-v_0-v_1 \equiv F/2+q/4+O(1)\pmod q .
$$
This point lies in the half-circle containing $F$, within a bounded number of steps of the reserved location scaled to the actual grid. Its value is at least 30. Indeed all ordinary bands, switches, height-15 intervals and axes with their ramps stay away from this location by the separation margins. In this neighborhood there are only the 30,31 alternation and possibly the reflected origin ramp, which has heights at least 30. This explains the choice of phase on the two halves.

If all three values are below 29, the separation calculation leaves only the intended ordinary triples and the switch triples $u,z,z$. The latter all have values at least 20. For an ordinary triple, lift the three band intervals to the line with the appropriate multiple of $q$ in the target sum. The target belongs to their interval sum by the input and output construction. The lift is unique since the three band widths with buffers sum to less than $q$.

Project each argument into its band. If the total projection distance is $D$, the sum of the heights drops by exactly $D$, since all outside points in question are on unit ramps. The projected sum of positions differs from the target by at most $D$. Move within the three intervals in the common direction needed to restore the target. This is possible because it lies in their interval sum. The displacements total at most $D$, so the heights can increase by at most $D$. The restored triple has height sum at least 60 by the interior inequality. The original sum was therefore at least 60 too.

Every edge of slope $+1$ participates in an additive triangle. For $s,t\ge0$ with $s+t\le1$ and such an edge starting at $x$,
$$
 G(x+s)+G(t)=G(x+s+t).
$$
For a slope $-1$ use the right endpoint and the negative side of the origin ramp. This includes the origin ramp itself. The remaining flat pieces and ordinary intervals were covered above. The equality with the third coordinate zero covers their reflections.

## Choosing the vertex

Return to heights divided by 60. Inside the finite polytope $\Pi_F(q)$ impose equality at every tight grid triple of the constructed function. Its grid restriction belongs to the resulting face. The rows of the interior table preserve all [doubling ties](PROOF.md) on the $N-1$ complete blocks $1,\ldots,N-1$. The difference of the first increments of blocks 2 and 1 is positive at the trial point. Choose a vertex maximizing that difference on the face. The finite argument gives $D\ge2^{N-3}$.

The new vertex is a vertex of $\Pi_F(q)$. Its linear interpolant is nonnegative, vanishes at zero and respects symmetry. On each unit triangle the subadditivity slack is affine and is nonnegative at its corners. These properties give minimality by the Gomory–Johnson minimality theorem. All the additive triangles and edges used above persist, since each unit piece is determined by its grid corners. Thus the covered-interval criterion applies. For a direct check, consider any midpoint decomposition of the final interpolant into valid functions. Minimality makes both summands minimal. Each summand is continuous at zero because it is nonnegative and bounded above by twice the interpolant. The inequalities $-h(-t)\le h(x+t)-h(x)\le h(t)$ then give continuity everywhere for either summand $h$. Their slacks are nonnegative and average to zero at every additive triple, so they vanish there individually. The interval lemma gives affinity on the open projections of the additive triangles, and continuity supplies the endpoints. The edge equalities transfer this property as above. Hence each summand is affine on every unit grid interval and agrees with the vertex at every grid point by finite extremality. The summands must coincide. Rescaling positions by $1/q$ completes the construction.

Finally take $N=\lfloor q/C_\eta\rfloor$. This proves a lower bound $\log_2 D\ge\lfloor q/C_\eta\rfloor-3$. The use of a compact subinterval of $(0,1)$ ensures the stated uniformity in the right side. It leaves open the behavior of this construction when $F/q$ approaches an endpoint.
