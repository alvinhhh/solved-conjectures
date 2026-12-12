# A binary lower bound for distinct rational powers

A factor is a contiguous subword. A positive integer $p$ is a period of a word $v$ if $v_i=v_{i+p}$ whenever $0\le i<i+p<|v|$. Write $\mathrm{RP}(w)$ for the number of distinct nonempty factors $v$ of $w$ having a period $p$ with $2p\le |v|$. Each string counts once, regardless of its occurrences or possible periods. This is the rational-power count of [Li and Song, §§2–3](https://arxiv.org/pdf/2605.14955v1). Indeed, dividing $|v|$ by $p$ expresses $v$ as at least two copies of its first $p$ letters followed by a possibly empty prefix of that block. Conversely, every such concatenation has period $p$.

Let $\mathrm{RP}_2(n)$ be the maximum of $\mathrm{RP}(w)$ over $w\in\{a,b\}^n$, and let $\phi=(1+\sqrt5)/2$.

**Theorem.** For every integer $n\ge 0$,
$$
\mathrm{RP}_2(n)\ \ge\ \frac{\phi}{14}n^2-n.
$$

Li and Song record a binary Fibonacci construction and its pattern of least periods in an experimental section of their [public v1 TeX source](https://arxiv.org/src/2605.14955v1) excluded from the rendered paper. We use the same pattern at a variable depth. The two parameters are the depth and the length of the first nontrivial block. For $n\ge25$ they let us choose a final period within $\sqrt n/4$ of $\phi n/7$. The last section gives the precise relation with their experiment.

## Counting in one periodic segment

A related count of factors of exponent at least two in a periodic segment appears in [Parshina and Puzynina, *Finite and infinite closed-rich words*, proof of Proposition 7](https://arxiv.org/pdf/2111.00863v3#page=8). Here we use a coprimality condition to distinguish the starting positions.

Suppose a binary segment of length $2p+e$, with $p\ge1$ and $e\ge0$, has period $p$. Suppose also that the number of $b$'s in its first $p$ letters is coprime to $p$. Put $r=\min(p,e+1)$. The segment contains exactly
$$
J(p,e)=\sum_{i=0}^{r-1}(e+1-i)=\frac{r(2e+3-r)}2
\tag{1}
$$
distinct factors of length at least $2p$, all of least period $p$.

To see this, write $B$ for the first $p$ letters. The length-$p$ blocks in the segment are rotations of $B$, determined by their starting positions modulo $p$. Two different residues cannot give the same rotation. Otherwise a shift by some $0<d<p$ would preserve $B$ on the cyclic set of $p$ positions. Every orbit of the shift has the same size, the least positive $h$ with $p\mid hd$. Then $h>1$ divides both $p$ and the number of $b$'s, since each orbit has a constant letter. This contradicts coprimality.

Any factor of length at least $2p$ inherits period $p$. A smaller period $d$ would make its length-$p$ blocks at offsets $0$ and $d$ equal, which we just ruled out. For each starting residue $i\in\{0,\ldots,p-1\}$, a factor of the required length first fits at position $i$ precisely when $i\le e$. There it has $e+1-i$ possible lengths, from $2p$ through $2p+e-i$. Later starts with the same residue reproduce strings already seen there. The first $p$ letters distinguish different residues, and the lengths distinguish the remaining choices. This proves (1), including $p=1$ and $e=0$. In particular, contributions from segments with different least periods can be added even when the segments overlap.

## The Fibonacci blocks

For an integer $m\ge2$ define
$$
U_0=a,\qquad U_1=a^{m-1}b,\qquad U_{j+2}=U_{j+1}U_j.
$$
Set $p_j=|U_j|$ and let $c_j$ be the number of $b$'s in $U_j$. Both sequences satisfy the Fibonacci recurrence, starting at $(1,m)$ and $(0,1)$ respectively. The lengths increase strictly. The determinant $p_jc_{j+1}-p_{j+1}c_j$ starts at $1$ and changes sign at each step, so $\gcd(p_j,c_j)=1$.

We need two prefix properties.

1. For $X=U_j$ and $Y=U_{j+1}$ the words $YX$ and $XY$ agree on their first $|X|+|Y|-2$ letters. At $j=0$ both start with $a^{m-1}$. Passing from $(X,Y)$ to $(Y,YX)$ gives $YXY$ and $YYX$. Removing the common $Y$ leaves the previous comparison in reverse order.
2. For $2\le j\le K$, the square $U_j^2$ is a prefix of $U_K^2$. Each $U_i$ is a prefix of $U_{i+1}$, including $i=0$ since $m\ge2$. Now compare
   $$
   U_j^2=U_jU_{j-1}U_{j-2},\qquad
   U_{j+1}^2=U_jU_{j-1}U_jU_{j-1}.
   $$
   The claim follows by iteration because $U_{j-2}$ is a prefix of $U_j$.

Fix $K\ge3$ and write $L=p_K$, $P=p_{K-1}$. Let $w$ be any length-$n$ segment of the infinite repetition of $U_K$, where $n\ge3L$. The first block boundary in $w$ is at an offset in $[0,L-1]$, so $w$ contains $U_K^2$. We count three groups of factors according to their least periods.

**Periods $p_j$ for $1\le j\le K-2$.** Write $X=U_j$, $Y=U_{j+1}$, $x=p_j$, $y=p_{j+1}$. By the second prefix property, $w$ contains $U_{j+2}^2=YXYX$. Within this square the blocks of length $x+y$ at offsets $0,y,y+x$ are $YX,XY,YX$. They agree for $x+y-2$ letters by the first property. Comparing the last two gives a segment starting at $y$ of length $2x+y-2$ with period $x$ and first block $X$. In (1) we have $e=y-2$ and $r=x$ since $y\ge x+1$. Its contribution is
$$
J(x,y-2)=xy-\frac{x^2+x}{2}.
$$

**Period $P$.** Take $j=K-2$ in the same square. Now $y=P$ and $x=L-P$. Comparing the first two blocks gives a segment starting at $0$ of length $2P+x-2$ with period $P$ and first block $Y$. Since $2\le x<P$, we have $e=x-2\ge0$ and $r=x-1$. Its contribution is
$$
J(P,x-2)=\frac{(L-P)(L-P-1)}2.
$$

**Period $L$.** The whole word has period $L$ and its first $L$ letters form a rotation of $U_K$, preserving the count $c_K$. Since $n\ge3L$, (1) gives
$$
J(L,n-2L)=nL-\frac52L^2+\frac32L.
$$

All the coprimality conditions follow from the determinant. To sum the first group, put $Q(y,x)=y^2/2-yx+x^2$. Then
$$
Q(x+y,y)-Q(y,x)=xy-x^2/2.
$$
Also $\sum_{j=1}^{K-2}p_j=L-p_2$ by summing $p_j=p_{j+2}-p_{j+1}$, and $Q(p_2,p_1)=(m^2+1)/2$ since $p_2=m+1$. The first group therefore contributes $Q(L,P)-(m^2+1)/2-(L-p_2)/2$. Adding all three groups gives
$$
\mathrm{RP}(w)\ \ge\ A(n,L,P,m)
:= nL-\frac32L^2-2LP+\frac32P^2+\frac{L+P+m-m^2}{2}.
\tag{2}
$$
There are also $m-1$ more factors $a^2,\ldots,a^m$, since $U_3=a^{m-1}ba^mb$ is a prefix of $U_K$. Their least period $1$ is below $p_1=m$. We will only need this extra term when comparing with the experiment.

## Choosing the period at every length

Let $\tau=\phi-1=1/\phi$. Then $\tau^2=1-\tau$ and $3/5<\tau<2/3$, as follows from $8/5<\phi<5/3$. For the moment take any admissible $m,K$ and set
$$
z=\phi n/7,\qquad \delta=P-\tau L.
$$
Substituting $P=\tau L+\delta$ and completing the square, using $7\tau z=n$, gives
$$
nL-\frac32L^2-2LP+\frac32P^2
=\frac{\phi}{14}n^2-\frac{7\tau}{2}(L-z)^2
 +(3\tau-2)L\delta+\frac32\delta^2.
\tag{3}
$$
The error from $\delta$ is controlled by the identity $E(v,u+v)=-E(u,v)$ for $E(u,v)=u^2+uv-v^2$. Indeed,
$$
|E(P,L)|=|E(1,m)|=m^2-m-1\le m^2,\qquad
E(P,L)=\delta^2+(2\tau+1)L\delta.
$$
If $\delta\ge0$, this gives $L\delta\le m^2$ directly, and the inequality also holds if $\delta<0$. Since $-1/5<3\tau-2<0$, the mixed term in (3) is at least $-m^2/5$.

Now suppose $n\ge25$. Write $F_0=0$, $F_1=1$, $F_{j+2}=F_{j+1}+F_j$. The length recurrence gives $p_j=F_jm+F_{j-1}$ for $j\ge1$. Choose $K$ largest with $F_K\le\sqrt n/2$. Such an index exists because the sequence increases strictly from $F_2$ onward, and $K\ge3$ since $F_3=2$. With $F=F_K$ and $H=F_{K-1}$ we have
$$
\frac{\sqrt n}{4}< F\le\frac{\sqrt n}{2}\le\frac n{10},
\qquad \frac F2\le H\le\frac{2F}{3}.
$$
The first strict inequality uses $2F\ge F_{K+1}>\sqrt n/2$. The bounds on $H$ follow from $F=H+F_{K-2}$ and $F_{K-2}\le H\le2F_{K-2}$.

Choose $m$ to be a nearest integer to $(z-H)/F$, breaking ties either way. Since $n/F\ge10$ and $H/F\le2/3$, the target exceeds $16/7-2/3>3/2$, so $m\ge2$. Thus
$$
|L-z|\le F/2\le\sqrt n/4,\qquad
L\le z+F/2<\left(\frac5{21}+\frac1{20}\right)n<n/3.
$$
Also $mF=L-H\le z$, giving $m\le z/F<(20/21)\sqrt n$ and hence $m^2<n$. All hypotheses of (2) hold. Substituting (3) into (2), discarding the positive linear terms and $3\delta^2/2$, and using $7\tau/2<7/3$, we obtain
$$
\mathrm{RP}(w)\ge \frac{\phi}{14}n^2-
 \left(\frac7{48}+\frac15+\frac12\right)n
 \ge \frac{\phi}{14}n^2-n.
$$

For $0\le n\le8$ the asserted lower bound is nonpositive because $\phi/14<5/42$. For $9\le n\le24$, take the first $n$ letters of the repetition of $aab$. Formula (1) with $p=3$, $e=n-6$ and one $b$ in the first block gives $3n-18$ factors. This suffices since $42(4n-18)-5n^2$ is concave and has endpoint values $351$ and $396$. This proves the theorem.

## Relation to the Li–Song experiment

In [Li and Song, *On the Number of Rational Power Factors in a Finite Word*, arXiv:2605.14955v1](https://arxiv.org/abs/2605.14955v1), §6 reports a simulation near $0.115n^2$. The [TeX archive](https://arxiv.org/src/2605.14955v1), in the excluded block of `mainthm.tex` at lines 678–911, gives more detail. Let $f_j$ be the length-$j$ prefix of the fixed point beginning with $0$ of $0\mapsto01$, $1\mapsto0$. For an integer $t\ge1$ put $h_t(0)=a^tb$, $h_t(1)=a^{t-1}b$, extending by concatenation. Their example is
$$
W_{t,d}=h_t(f_{55})^4 h_t(f_{17})a^d,\qquad
0\le d\le t-1,\qquad n=237t+147+d.
$$
They tabulate the least periods
$$
1,\ t,\ t+1,\ 2t+1,\ 3t+2,\ 5t+3,\ 8t+5,\ 13t+8,\ 21t+13,\ 34t+21,\ 55t+34
$$
and report the leading coefficient $3025/26176$ for $d=\lfloor53t/55\rfloor$.

The following argument gives the polynomial reported in the source as a lower bound. Take $m=t\ge2$. Define $V_1=1$, $V_2=0$, $V_{j+2}=V_{j+1}V_j$. The substitution defining the fixed point sends $V_j$ to $V_{j+1}$ by induction. Thus $V_j$ for $j\ge2$ is a prefix of the fixed point with length $F_j$, and $V_{10}=f_{55}$. Directly for $j=1,2$, then by applying the recurrence to both families, we have
$$
U_jU_1=U_1 h_t(V_j).
$$
In particular $U_{10}$ starts with $U_1$, and removing this prefix and appending it at the end gives $h_t(f_{55})$. The latter has length $55t+34$. The next letter after $f_{17}$ in $f_{55}$ has image beginning with at least $t-1$ copies of $a$, so $W_{t,d}$ is a segment of the repetition of $U_{10}$. The formula for $n$ follows from the eleven zeros and six ones in $f_{17}=01001010010010100$.

For $K=10$ we have $L=55t+34$, $P=34t+21$ and $n\ge4L$. Applying (2) and including the $t-1$ unary factors gives
$$
\mathrm{RP}(W_{t,d})\ge6491t^2+8099t+2524+d(55t+34).
$$
The same bound holds at $t=1$. In the counting argument with $m=1$, the lengths increase strictly from $p_1$ onward. The first prefix comparison starts with zero letters of agreement. Square nesting is only needed from $U_3^2$ onward, for which it suffices that $U_i$ is a prefix of $U_{i+1}$ for $i\ge1$. The period-$P$ count still has $L-P=p_8=34\ge2$, and period $1$ is already included as $p_1$.

For their choice of $d$, the right side is $6544t^2+O(t)$ and $n=(13088/55)t+O(1)$. The resulting coefficient is $6544(55/13088)^2=3025/26176$. This calculation needs no assumption that the reported list exhausts all factors. Allowing the depth to grow and rounding the initial length as above yields the coefficient $\phi/14$ uniformly in $n$.
