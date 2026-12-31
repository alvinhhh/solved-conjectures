# Changing one forced comparison orders the descent counts

The answer to [Question 13(b), page 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p16/pdf/#page=10) of Athanasiadis, Douvropoulos and Kalampogia-Evangelinou, also [Question 3.6(b) of the preprint](https://arxiv.org/pdf/2307.04839v3#page=9), is **yes**. All comparisons are strict when at least one position is prescribed and at least one is free.

## A stronger statement

Mark each of the $n-1$ positions of a permutation with $A,D$ or $*$, prescribing an ascent, a descent, or leaving the comparison free. Count descents only at the $r$ free positions. For a particular prescribed position, write $u_k$ and $d_k$ for the numbers of permutations with count $k$ if this position has mark $A$ and $D$, respectively. All other marks stay fixed.

**Single comparison theorem.** For $0\le k<r$,

$$
u_{k+1}d_k>u_k d_{k+1}.
$$

All the counts at $0,\ldots,r$ are positive. Indeed, prescribe the desired number of free descents in any locations. A path with any orientation is acyclic, so a linear extension realizes the resulting comparisons.

To deduce the question, make $T\subseteq[n-1]$ the free set and prescribe descents everywhere else. Change the prescribed descents into ascents one by one. The final counts are $h_k(T)$, enumerating permutations with descent set contained in $T$ by their number of descents. Complementing all values by $x\mapsto n+1-x$ identifies the initial counts with $h_{r-k}(T)$. The ratio of final to initial counts is the product of the ratios for the individual changes. Hence $h_k(T)/h_{r-k}(T)$ is strictly increasing if there is at least one change and $r>0$. With no prescribed positions it is identically one. When $r=0$ there is no inequality to check.

## The last value records the direction of the bias

Use independent uniform variables on $(0,1)$ in place of permutation entries. Their relative order is uniform and ties have probability zero. For any marked path with $m$ free positions, let $f_k(t)$ denote the joint density at last value $t$ of satisfying the prescriptions and having $k$ free descents. Set $f_k=0$ outside $0\le k\le m$. On one vertex $f_0=1$. Appending a new vertex replaces $f$ by $F$ given by

$$
\begin{aligned}
A:\quad F_k(t)&=\int_0^t f_k(s)\,ds,\\
D:\quad F_k(t)&=\int_t^1 f_k(s)\,ds,\\
*:\quad F_k(t)&=\int_0^t f_k(s)\,ds+\int_t^1 f_{k-1}(s)\,ds.
\end{aligned}
$$

These formulas follow by integrating over the previous last value. They give polynomials, strictly positive on $(0,1)$ for all valid indices.

We prove two properties together by induction. For all interior arguments,

1. $f_{k+1}(t)/f_k(t)$ is strictly decreasing in $t$ for $0\le k<m$.
2. For $0\le k\le m$ and arbitrary $s,t\in(0,1)$,
   $$
   f_k(s)f_k(t)>f_{k+1}(s)f_{k-1}(t).
   $$

Both hold for a single vertex. A prescribed comparison preserves the second property by integrating the two arguments independently over their corresponding intervals. It preserves the first since the new ratio is the $f_k$-weighted average of the old ratio over $(0,t)$ or $(t,1)$. As $t$ increases, one either adds strictly smaller values or removes strictly larger ones.

For a free comparison take $0\le k\le m$, and abbreviate
$a=f_{k-1}(t), b=f_k(t), c=f_{k+1}(t), F=F_k(t), G=F_{k+1}(t)$.
Then

$$
bG>cF,\qquad bF>aG.
$$

For the first inequality integrate $b f_{k+1}(s)\ge c f_k(s)$ below $t$ by property 1 and $b f_k(s)>c f_{k-1}(s)$ above $t$ by property 2. For the second, integrate $b f_k(s)>a f_{k+1}(s)$ below $t$ by property 2 and $b f_{k-1}(s)\ge a f_k(s)$ above $t$ by property 1. Comparisons with an absent neighbor in property 1 are equalities of zeros. Thus

$$
G'F-GF'=(c-b)F-(b-a)G=(cF-bG)+(aG-bF)<0,
$$

giving property 1 for the new path. For $1\le k\le m$ use the endpoint identities for a free step and the strict decrease just proved to get

$$
\frac{F_{k+1}(s)}{F_k(s)}
<\frac{F_{k+1}(0)}{F_k(0)}
=\frac{\int_0^1 f_k}{\int_0^1 f_{k-1}}
=\frac{F_k(1)}{F_{k-1}(1)}
<\frac{F_k(t)}{F_{k-1}(t)} .
$$

Both endpoint denominators are positive. This proves property 2, since the extreme indices have a zero neighbor.

Two consequences will be useful. First, the probabilities $a_k=\int_0^1 f_k(t)\,dt$ are log-concave by integrating property 2 in both variables. The same holds after normalizing by the probability of satisfying the prescriptions. Second, increasing the count by one shifts the conditional last value strictly down in stochastic order. Indeed, for $0<z<1$, integrate

$$
f_{k+1}(s) f_k(t)>f_k(s) f_{k+1}(t)
\quad (0<s<z<t<1).
$$

Dividing by $a_ka_{k+1}$ and cancelling the product of the two lower-tail probabilities gives a strictly larger conditional CDF at $z$ for the higher count. For the **first** value the direction reverses. Reverse the path and replace each variable $X$ by $1-X$. This preserves the comparison signs in reverse order and preserves the count, while sending the first value to one minus the last.

## How the count splits

Here is the needed two-variable form of the conditional monotonicity argument. Take independent integer counts $I,J$ with log-concave masses $a_i,b_j$ positive on $0,\dots,p$ and $0,\dots,q$, respectively, and zero outside. Given $I+J=k$, the unnormalized weights of $I=i$ are $w_k(i)=a_i b_{k-i}$. For $i<j$,

$$
w_{k+1}(i)w_k(j)\le w_k(i)w_{k+1}(j).
$$

This follows from the decreasing consecutive ratios of $b$ since $k-j<k-i$. If the left side is positive, both intermediate indices lie in the support, so zeros cause no exception.

Let $P_k(t)=\Pr(I\le t\mid I+J=k)$. For $0\le k<p+q$, summing over $i\le t<j$ and dividing by the two normalizing constants gives $P_{k+1}(t)\le P_k(t)$. Applying the same argument to $J$ and using $I=k-J$ at total $k$ gives the other inequality

$$
P_k(t-1)\le P_{k+1}(t)\le P_k(t)
$$

for every integer $t$. Consequently the two conditional splits can be coupled so that one coordinate stays put and the other increases by exactly one. Indeed, draw the first coordinate at each total using the same uniform quantile in these two CDFs. The two inequalities say the new first coordinate lies between the old one and the old one plus one. The second coordinate is determined by subtraction.

## Cutting at the prescribed position

Temporarily omit the comparison in question. Conditional on the other prescriptions, the left and right paths are independent. Let their free counts be $I,J$, and let $X$ be the last value on the left and $Y$ the first on the right. The paths may have just one vertex. Both count laws have the log-concavity and full interval support just proved.

Given the separate counts $i,j$, the two endpoint values are independent. The probability

$$
b(i,j)=\Pr(X<Y\mid I=i,J=j)
$$

is strictly increasing in each count whenever that count can increase. For an increase in $i$, average the strict increase of the conditional CDF of $X$ at $Y$. For an increase in $j$, average the strict increase of the conditional survival probability of $Y$ at $X$. Every endpoint lies in $(0,1)$ almost surely.

Under the adjacent-total coupling, $b$ therefore increases strictly on every matched pair of splits. Its conditional average given $I+J=k$ is strictly increasing in $k$. By uniformity of the underlying permutation that average is precisely

$$
\Pr(X<Y\mid I+J=k)=\frac{u_k}{u_k+d_k}.
$$

Cross multiplication gives the single comparison theorem and completes the proof.
