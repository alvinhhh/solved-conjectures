# A joint limit for all power ranks away from time zero

Take one uniform matching in $B_n$. Write $I_n$ for its positive
index, $S_n$ for its eventual rank and $r_j$ for the rank of
its $j$-th power. Define $R_n$ by linear interpolation of
$R_n(j/\sqrt n)=r_j/\sqrt n$. For a continuous path $f$ on
$[0,1]$ and threshold $x>0$, write
$$
 V_x(f)=\sup_{0=t_0<\cdots<t_m=1}
    \sum_{i=1}^m\bigl(|f(t_i)-f(t_{i-1})|-x\bigr)_+ .
$$
This is [truncated variation](https://arxiv.org/abs/0912.4533).
Let $B$ be a standard Brownian bridge of length one from zero to
zero, with local time
$$
 L=\lim_{\epsilon\downarrow0}
        \frac{1}{2\epsilon}\int_0^1\mathbf 1_{\{|B(t)|\le\epsilon\}}\,dt
$$
at zero. A limit in probability suffices here.

**Theorem.** Jointly, with the function coordinate in the topology
of uniform convergence on compact subsets of $(0,\infty)$,
$$
 \left(\frac{I_n}{\sqrt n},\frac{S_n}{\sqrt n},R_n\right)
 \ \Longrightarrow\
 \left(\max_{0\le t\le1}|B(t)|,\ L,\
        \bigl(L+V_x(|B|)\bigr)_{x>0}\right).                    \tag{8}
$$
Thus the same bridge gives the transient ranks, the plateau time
and the final height. The [marginal limits](LIMITS.md) also follow
by direct coefficient extraction.

A precedent for a reflecting bridge in the study of iterations is
[Aldous and Pitman on uniform random mappings](https://doi.org/10.1002/rsa.3240050402).
Here the sample space consists of matchings, with multiplication
by stacking. The proof uses a generating series identity and
incorporates a correction for the difference between the two
counting measures on matchings and walks.

## Keeping all the rank drops

A Dyck path is a nonnegative nearest-neighbor walk returning to
zero. One round of pruning removes all adjacent up-down pairs
(peaks) simultaneously. Write $h_j$ for the number of peaks after
$j$ rounds, starting at $j=0$. Let $Q$ be the ordinary series
of Dyck paths with weight $z$ per step and $t_j$ per peak in
round $j$, including the empty path. These statistics add under
concatenation because a join at height zero cannot itself be a peak.

Let $F$ count Brauer diagrams with weight $z^n/n!$, $y$ per unit
of stable rank and $t_j$ per unit of
$h_j=(r_j-r_{j+1})/2$. Then
$$
                      F=\frac{\sqrt Q}{1-yz Q}.                 \tag{9}
$$
To see this first restrict diagrams to rank plateau by $i$ and
paths to height at most $i$. Use subscript $i$ on both series.
Put $T=z^2t_0$. To reverse the first pruning, insert an arbitrary
string of peaks at each vertex of the smaller path. The insertion
must be nonempty at every old peak, since its two surviving steps
were not adjacent before the pruning. Conversely these conditions
are sufficient, and the insertion lengths are unique. Hence
$$
 Q_i(z;t_0,t_1,\ldots)=(1-T)^{-1}
 Q_{i-1}(z/(1-T);Tt_1,t_2,\ldots).
$$
Every old step accounts for one factor $(1-T)^{-1}$ and the
initial vertex accounts for one more. An old peak contributes
the additional $T$. In the [diagram recurrence](PROOF.md)
the substitution is the same, since the new rank-drop sequence
after the first term is precisely the old one, and the factor
outside is $(1-T)^{-1/2}$. At $i=0$ we have $Q_0=1$ and
$F_0=(1-yz)^{-1}$. Induction and coefficientwise passage to
the limit give (9).

Allow a walk to take horizontal steps at height zero only. Count
each such step by $yz$ and use all the same peak weights. Its
ordinary series for returns to zero is
$$
                    W=\frac{Q}{1-yz Q},\qquad F=Q^{-1/2}W.      \tag{10}
$$
Indeed the horizontal steps separate the path into an ordered
sequence of possibly empty Dyck paths. For any such return let
$H$ be its maximum height and $C$ its number of horizontal steps.
Each pruning lowers a nonzero maximum by one. Its analogues of
$J$, $S_n$ and $r_j$ are therefore $H$, $C$ and the length
$C+2\sum_{k\ge j}h_k$ after $j$ rounds. The index differs from
$J$ by at most one.

## Pruning and truncated variation

For a return path $f$ interpolated between successive steps on
$[0,1]$, the number of **nonhorizontal** steps after $j$ rounds
equals $V_j(f)$, using total variation for $V_0$. In fact if $g$
is obtained by pruning once then
$$
                         V_j(f)=V_{j-1}(g)\qquad(j\ge1).
$$
Take constant zero for the empty path. An optimizing partition
can use just turning points and the endpoints. To verify this,
replace monotone stretches by straight segments, which preserves
the ordered values available. For any fixed number of cuts in
each segment the objective is convex on the product of ordered
simplices of cut positions. Its maximum occurs at a vertex.
Repeated cuts may be discarded.

Map these selected turning points from $f$ to $g$ by lowering
each peak by one and keeping each valley and endpoint at its old
height. The resulting points occur in order, allowing coincident
points. Differences change by at most one. This proves
$V_j(f)\le V_{j-1}(g)$. Conversely an extremizing sequence in $g$
can alternate peaks and valleys, omitting intermediate points of
monotone triples since splitting a monotone increment cannot help.
Every selected interior high point can be taken at a peak and
every low point at a valley. Indeed one can take the largest
value between its two neighboring lows for each high and the
smallest between neighboring highs for each low, or choose a
minimal-length optimum and improve any point not locally extremal.
Horizontal stretches at zero can be collapsed for this purpose.
Lift each such peak by one using a mandatory inserted peak, with
valleys and endpoints unchanged. Every absolute nonzero increment
increases by one. This proves the reverse inequality and the claim.

For fixed continuous $f$, $V_x(f)$ is finite on $x>0$, by uniform
continuity, and is convex in $x$ as a supremum of convex functions.
In particular it is continuous there. If $\|f-g\|_\infty\le\eta$
then for $x>2\eta$,
$$
                 V_{x+2\eta}(f)\le V_x(g)\le V_{x-2\eta}(f).
$$
Together these facts give continuity into the stated function
space. They also permit rounding a varying threshold to the
adjacent mesh points and interpolating. Thus the rank coordinate
of a walk with heights divided by $\sqrt n$ follows from the
walk itself and its horizontal step count.

## The uniform return walk

Fold a simple symmetric random walk $Z$ from zero by
$f_k=|Z_k+1/2|-1/2$. From positive height there are two choices
of step. At zero the choices are an up step and a horizontal step.
The original walk is determined by the folded walk, switching
sides on each horizontal step. The terminal condition $f_n=0$
is $Z_n=0$ for even $n$ and $Z_n=-1$ for odd $n$. Conditioning on
this event therefore gives the uniform return counted by $W$.

We include the probabilistic argument to fix the local time
normalization. Under this conditioning the scaled interpolated
walk $Z/\sqrt n$ tends to $B$. For example, apply Donsker's
theorem up to any fixed time $t<1$ and weight the prefix by
$$
 \frac{p_{n-k}(b_n-Z_k)}{p_n(b_n)},\qquad
 k=\lfloor nt\rfloor,\quad b_n\in\{0,-1\}
$$
with the appropriate terminal parity. Here $p$ denotes the
symmetric walk probabilities. This ratio is bounded for fixed $t$
and converges uniformly on compact sets of $Z_k/\sqrt n$ to the
Brownian bridge density
$(1-t)^{-1/2}\exp(-(Z_k/\sqrt n)^2/(2(1-t)))$ in the sense that
the difference tends to zero. Both claims follow from the
binomial estimates in [the coefficient argument](LIMITS.md).
Reversing the conditioned walk gives the same tightness near
the other endpoint, starting instead at $b_n/\sqrt n\to0$.
Consequently $f/\sqrt n$ tends to $|B|$.

The horizontal steps count crossings of the edge $(-1,0)$.
For an unconditioned walk of length $m$ from $0$ or $-1$, let
$N_a$ count visits to $a$ before steps, excluding the final point.
The crossing count minus $(N_0+N_{-1})/2$ is a martingale sum
with second moment bounded by a constant times $\sqrt m$, since
$\sup_a\mathbb E N_a=O(\sqrt m)$. Also
$$
 \mathbb E(N_a-N_0)^2\le C_0\bigl(a^2+(|a|+1)\sqrt m\bigr).
$$
Indeed the discrete identity
$$
 |Z_m-a|-|Z_0-a|=
 \sum_{k<m}\operatorname{sgn}(Z_k-a)(Z_{k+1}-Z_k)+N_a
$$
uses sign zero at zero. Subtract the identity with $a=0$. The
endpoint terms cost at most $2|a|$ in absolute value and the
difference of the martingale sums is supported on visits between
the two levels, including endpoints. Martingale orthogonality gives
the bound.

Apply both estimates separately on the first half of the bridge
and on the reversed second half. The density ratios for these
segments are bounded by an absolute constant. Reversing changes
visit counts for each level by at most one. It follows that
$C/\sqrt n$ can be replaced by
$$
    \frac{1}{(2q+1)\sqrt n}\sum_{a=-q}^q N_a,\qquad
    q=\lfloor\epsilon\sqrt n\rfloor,
$$
with mean square error $O(\epsilon^2+\epsilon+n^{-1/2})$
by averaging the preceding bounds. At fixed $\epsilon>0$ this
quantity converges jointly with the path to the occupation
average in the definition of $L$. Indeed the step and interpolated
paths differ by at most $1/\sqrt n$, and the limiting path spends
zero time at either boundary almost surely by its one-time densities.
The averages on the bridge are Cauchy in mean square as
$\epsilon\downarrow0$ by applying the same error estimate to two
bandwidths and passing to their bounded fixed-bandwidth limits.
Thus the usual approximation argument gives joint convergence of
the path and $C/\sqrt n$ to $(|B|,L)$ after folding. The maximum
and truncated variation now give (8) for the walk statistics.

## Removing the extra factor in (10)

The formal inverse square root in (10) gives a signed convolution.
Let $A$ count nonempty Dyck paths which return to zero for the
first time at their end. Since peak statistics add under
concatenation, $Q=(1-A)^{-1}$. The constant term of
$Q^{-1/2}=(1-A)^{1/2}$ is one and every remaining coefficient
is nonpositive, even with the peak markers present. One may
realize it as a weighted sum over sequences of first-return paths,
using the binomial expansion.

With all markers one, write $b_k'$ for the coefficient of $z^k$
in this factor. The series $Q$ then satisfies $Q=1+z^2Q^2$,
so $Q(1/2)=2$ and $\sum_k b_k'2^{-k}=1/\sqrt2$.
For $k>0$ one has $|b_k'|2^{-k}=O((k+1)^{-3/2})$.
In fact the absolute coefficients after the constant term are
bounded by those of $Q$ because every nonconstant binomial
coefficient of $\sqrt{1-A}$ has magnitude at most one.
Use the Catalan formula for $Q$ and Stirling.

The number of length-$m$ folded returns is
$w_m=\binom{m}{\lfloor m/2\rfloor}$. Divide (10) in degree $n$
by $C_n=(2n-1)!!/n!$. This identity holds separately for every
choice of $S_n$ and rank drops, hence for every bounded continuous
test of the three scaled statistics. A term with correction size
$k$ adds no horizontal steps. It changes the maximum by at most
$k$ and adds at most $k$ to every residual length, since peaks
prune separately on concatenated paths. For each fixed $k$ the
change after scaling vanishes. The replacement of $\sqrt{n-k}$
by $\sqrt n$ in both axes also preserves the limit, by local
uniform convergence and continuity of the limiting path.
The signed weight of this term is $b'_k w_{n-k}/C_n$, tending
to $\sqrt2\, b'_k 2^{-k}$.

Finally the sum of absolute weights for $k>K$ is bounded by
$$
 C_1\sum_{K<k\le n}(k+1)^{-3/2}
                  \sqrt{\frac{n+1}{n-k+1}}.
$$
Up to $n/2$ this is $O((K+1)^{-1/2})$, and beyond $n/2$ it is
$O(n^{-1/2})$. Thus we may pass to the limit first at fixed $K$
and then let $K$ increase. The limiting signed weights sum to one.
This proves (8).
