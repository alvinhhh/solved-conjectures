# A sharp interval for rows with separated cutoffs

Use the notation of [the lower bound](PROOF.md). Consider all the instances (1) satisfying
\[
 c_j\ge w_{j-1}\qquad(2\le j<b). \tag{4}
\]
For this class, with **every horizon required**, the sharp worst-case ratio lies in
\[
 \boxed{(1.66015,\ 1.66016]}.
\]
The lower bound is the 22-type example in the main proof, which satisfies (4). The upper bound is constructive. It also shows that the first-missed-count test (3) alone cannot exclude $1.66016$ even without (4). No upper bound for arbitrary decreasing matrices is asserted here.

## Accounting between successive deadlines

A sorted active type word through slot $T$ is specified by the counts $0=p_0\le p_1\le\cdots\le p_b=T$ with $p_j\le w_j$. Use $p_j-p_{j-1}$ copies of type $j$. Write
\[
 L_j=\sum_{h<j}\left[p_h a_h+d_h H(p_h-c_h-1)\right],\qquad
 J(k,c,q)=H(k-q)-H(\min(c,k)-q).
\]
At the last stage use $d_b=0$, $c_b=w_b$. Set $w_0=0$. For $w_{j-1}<k\le w_j$, put
\[
 B_j(k)=v_j H(k)+\sum_{h<j}d_h H(c_h),\qquad
 L_j(k)=L_j-v_j p_{j-1}(w_j-k).
\]
Here $B_j(k)$ is the score of taking only type $j$. The actual score satisfies
\[
 B_j(k)-F_k=L_j(k)+d_j J(k,c_j,p_j). \tag{5}
\]
At $k=w_j$, this follows from the telescoping argument of (3). Each earlier-type loss arises in exactly the first $p_h$ positions for that $h$. By (4) all types later than $j$ agree with $j+1$ through $w_j$. Going back to $k$, the first $p_{j-1}$ selections have already expired and lose $v_j(w_j-k)$ less each relative to type $j$. The loss after $p_j$ is the difference through $k$ between types $j$ and $j+1$, giving (5).

Let $s_1=1$ and for $j\ge2$ put
\[
 a=w_{j-1},\quad c=c_{j-1},\quad
 \delta=d_{j-1}/v_j,\qquad s_j=a+\lceil\delta(a-c)\rceil.
\]
Then $a<s_j\le w_j$ by $a_{j-1}\ge0$. At all $k\in[s_j,w_j]$, one has $M_k=B_j(k)$. For $j=1$ this follows by pointwise dominance. Otherwise at $a$ type $j-1$ maximizes the reward of each individual slot, as proved for (2). At $k=a+t$, types earlier than $j-1$ cannot improve on it and types later than $j$ cannot improve on $j$. In slot $u\le a$, the advantage of type $j$ over type $j-1$ equals
\[
 v_j\big[t-\delta(a-\max(c,u-1))\big].
\]
This is nonnegative for $k\ge s_j$.

**Interpolation lemma.** A guarantee at $a$ and $s_j$ extends to all intervening integer horizons for any sorted active word.

Indeed, compare increments from $a$ for $1\le t\le s_j-a$. For the optimum, the slotwise comparison just made gives
\[
 \frac{M_{a+t}-M_a}{v_j}
 =H(t)+\sum_{i=1}^{a-c-1}(t-\delta i)_+
       +(c+1)(t-\delta(a-c))_+. \tag{6}
\]
All the individual slot maxima can be realized together, since there are enough copies of both types. Dividing (6) by $H(t)$ gives a nondecreasing function on this integer interval. In fact for $t<s_j-a$ the positive excess terms have indices $1,\ldots,m$ for some $m\le a-c-1$, with $\delta(m+1)\ge t$. These terms sum to $mt-\delta H(m)$. Keeping those same terms at $t+1$ cannot lower their normalized sum, since
\[
 t[m(t+1)-\delta H(m)]-(t+2)[mt-\delta H(m)]
 =m[\delta(m+1)-t]\ge0.
\]
New positive terms only increase it.

For the chosen word, the column total at $a+i$ divided by $v_j i$ is
\[
 1+\frac{a-p_{j-1}}i-
 \frac{d_j}{v_j}\mathbf1_{a+i>\max(c_j,p_j)}
       \left(1+\frac{a-p_j}i\right).
\]
The expression is nonincreasing in $i$. Starting the subtraction can only decrease it. Thereafter the coefficient of $1/i$ is
$(1-d_j/v_j)(a-p_{j-1})+(d_j/v_j)(p_j-p_{j-1})\ge0$.
Taking weighted averages with weights $i$ shows $(F_{a+t}-F_a)/H(t)$ is nonincreasing. Thus $(F_{a+t}-M_{a+t}/R)/H(t)$ is nonincreasing if $F_a-M_a/R\ge0$, and nonnegativity at $s_j$ suffices. This proves the lemma.

## Choosing the counts

Set $R=5188/3125=1.66016$, $e=1-1/R$. At stage $j<b$ choose the least $q=p_j$ in $[p_{j-1},w_j]$ satisfying
\[
 d_j J(k,c_j,q)\le e B_j(k)-L_j(k)\quad(s_j\le k\le w_j). \tag{7}
\]
The right-hand side depends only on the earlier counts. At $j=b$ use $p_b=T$. It suffices to prove that these right-hand sides stay nonnegative, since $J(k,c_j,w_j)=0$. Then (5) and the interpolation lemma give the guarantee at all horizons through $T$, and all rewards stop after $T$.

## A scalar potential

For a function $P$ on nonnegative integers with $P(0)=0$ put
\[
 D(w,p)=eH(w)-wp+P(p), \qquad
 Z(c,q)=D(c,q)-H(q-c-1).
\]
We use the following inequalities proved below:
\[
 D(w,p)>0 \quad(w\ge1,\ 0\le p\le w),\qquad
 Z(c,q)\ge0 \quad(c,q\ge0), \tag{8}
\]
and, for $0\le p<q\le w$, $0\le c<w$,
\[
 D(w,p) Z(c,q)\ \ge\ [D(w,q)-D(w,p)] J(w,c,q-1). \tag{9}
\]

The invariant at the start of stage $j$ is
\[
 e B_j(w_j)-L_j\ge v_j D(w_j,p_{j-1}). \tag{10}
\]
It holds initially with equality. By the definitions, replacing $w_j$ on both sides by $k$ and $L_j$ by $L_j(k)$ preserves the gap exactly. This proves nonnegativity as needed for (7).

Write $w=w_j$, $v=v_j$, $d=d_j$, $c=c_j$ and $p=p_{j-1}$ in the following calculation. After setting $p_j=q$, direct substitution gives
\[
 \begin{aligned}
 e B_{j+1}(w_{j+1})-L_{j+1}-v_{j+1}D(w_{j+1},q)
 &= e B_j(w)-L_j-vD(w,p)\\
 &\quad + v\big[D(w,p)-D(w,q)\big]+dZ(c,q).
 \end{aligned}
\]
For $p=q$ this preserves (10) by (8). For $q>p$, minimality gives some $k\in[s_j,w_j]$ with
\[
 d J(k,c,q-1)>e B_j(k)-L_j(k)\ge vD(k,p).
\]
In particular $c<k$ and $q\le k$. Using (9) at $k$ yields
\[
 d Z(c,q)\ge v[D(k,q)-D(k,p)]\ge v[D(w,q)-D(w,p)],
\]
where the last difference decreases with the horizon. This proves (10) through the last stage, giving the claimed upper bound.

The recurrence (7) still constructs counts satisfying its deadline inequalities without (4). For any targets from the main proof, consider their first miss by these counts. Every earlier loss term in $L_j$ is then at least its counterpart in (3), and $J(w_j,c_j,p_j)\ge J(w_j,c_j,q_j-1)$ if $j<b$. Hence (3) cannot give a positive margin at every stage for this $R$. Without (4), equation (5) may have extra losses, so this last argument only bounds the strength of that particular test.

## Proof of the potential inequalities

Take $\lambda=3169/2000$, $\mu=-33/500$. For $p\ge27$ set $P(p)=\lambda p^2+\mu p$. For $p=0,\ldots,26$ the values of $10^7 P(p)$ are
~~~text
0, 16601600, 62971634, 146660168, 251555497, 416460352, 580375860,
772468966, 1012323170, 1336116783, 1626089972, 1929958261, 2274971495,
2672123605, 3108835937, 3577912425, 4120271011, 4696529044, 5208050959,
5755081889, 6339046024, 6974195373, 7668262329, 8379355478, 9145736636,
9952576461, 10799418858
~~~
In all cases $P(p)\ge\lambda p^2+\mu p$. Completing the square gives
\[
 D(w,p)\ge w^2 K(1/w),\qquad
 K(z)=\tfrac e2(1+z)-\frac{(1-\mu z)^2}{4\lambda}.
\]
The concave quadratic $K$ is positive at $0$ and $1$, proving the first part of (8), even without $p\le w$. Also $D(0,p)=P(p)\ge0$. If $c\ge q-1$ then $Z(c,q)=D(c,q)$. For $0\le c<q-1$,
\[
 Z(c,q)=P(q)-H(q-1)-H(c)/R\ge Z(q-1,q).
\]
In this range $J(w,c,q-1)$ is independent of $c$. This finishes (8) and reduces (9) to $q-1\le c<w$.

**Finite range.** For $1\le w\le512$ and each $1\le q\le w$, put $k=\min_{0\le p<q} D(w,p)$, $d=D(w,q)-k$. This minimum gives the hardest case of (9). If $d\le0$ the claim is immediate. Otherwise twice the gap
\[
 2 k D(c,q)-2d\,[H(w-q+1)-H(c-q+1)]
\]
is a quadratic in $c$ with positive leading coefficient $ke+d$ and linear coefficient $k(e-2q)+d(3-2q)$. Thus testing the nearest integer to the vertex clamped to $[q-1,w-1]$ suffices. All 89,886 nontrivial minima are nonnegative by the integer check in [barrier.py](barrier.py).

**Unbounded range.** For $w>512$, $q\le26$ gives $D(w,q)\le D(w,p)$ since the successive differences of the tabulated $P$ are at most 512. For $q\ge27$ and $x=q/w\le31/100$, the same follows from
\[
 D(w,q)-D(w,p)\le(q-p)[\lambda(q+p)+\mu-w]\le0.
\]
It remains to consider $x\in[31/100,1]$. Set $y=c/w$, $z=1/w$ and
\[
 I=\frac{(2\lambda x+\mu z-1)^2}{4\lambda}.
\]
Here $D(w,q)/w^2=K(z)+I$ and $D(w,p)/w^2\ge K(z)$. Twice the gap in (9), divided by $w^4$, is therefore bounded below by
\[
 2K(z)\left[\tfrac e2y(y+z)-xy+\lambda x^2+\mu xz\right]
 -I(1-y)(1+y-2x+3z)=A y^2+B y+C,
\]
where
\[
 A=eK+I,\quad B=(ez-2x)K+(3z-2x)I,\quad
 C=2K(\lambda x^2+\mu xz)-(1-2x+3z)I.
\]
We have $A>0$. The polynomial $4AC-B^2$ has degree at most six in each of $x,z$. On each rectangle with $0\le z\le1/512$ and $x$ in $[.31,.54]$, $[.54,.55]$, $[.55,1]$, respectively, all 49 tensor Bernstein coefficients of bidegree $(6,6)$ exceed $2/10^6$. The basis functions are nonnegative and sum to one, proving strict positivity throughout.

The exact check uses `python3 -B barrier.py`. To compute the coefficients, map each interval affinely to $[0,1]$ and interpolate at $i/6$ for $0\le i\le6$ in both variables. In the Lagrange polynomial for node $i/6$, write each factor $(6t-j)/(i-j)$ as $[-j(1-t)+(6-j)t]/(i-j)$. Dividing the coefficient of $(1-t)^{6-h}t^h$ by $\binom6h$ yields the Bernstein coefficient. Interpolation is exact by the degree bound. This verifies a polynomial inequality on the entire domain, completing the proof.

The [example checks](audit.py) also construct the chosen words for the 37-row, 7,680-row and 527,593-row instances and verify the guarantee directly at every active horizon. The general result follows from the potential inequalities and interpolation lemma.
