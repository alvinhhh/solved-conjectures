# A factor of 41/19 for cumulative incremental selection

**Theorem.** For every nonnegative \(n\times n\) matrix \(S\) with weakly decreasing rows, a deterministic rule using \(O(n^2)\) arithmetic operations produces a permutation \(\pi\) such that, for all permutations \(\sigma\) and all \(1\le k\le n\),
\[
 F_k(\sigma)\le \frac{41}{19}F_k(\pi),\qquad
 F_k(\pi)=\sum_{a=1}^k\sum_{t=a}^k S_{\pi(a)}(t).
\]
In particular the same permutation works at every horizon, including those with zero reward.

The problem is that of Julian Born, Yann Disser, Maximilian J. Stahlberg and Linda Thelen, *Cumulative Incremental Maximization of Decreasing Sequences*, [§1.1](https://arxiv.org/pdf/2612.24552v1#page=2). The argument builds on the [87/40 comparison proof](../windows/PROOF.md) and its [continuous tail allocation](../windows/OPTIMUM.md). We give a backward recurrence for the score, use the continuous allocation directly with a variation bound, and give a discrete allocation by equalizing remaining endpoint shortfalls. The ratio improves \(87/40\) by \(13/760\). No sharpness claim is made for either the selection problem or this family of scores.

## 1. Score

Write \(\rho=41/19,\ r=27/8,\ j=1/r,\ c=.281,\ s=1.7748\). All finite decimals in this proof are rational. Set \(p_0=1\). Each pair of columns gives \(10^5p_i,w_i^*\) for \(1\le i\le m=36\). Read down each pair, then move to the next pair.

\[
\begin{array}{rr|rr|rr|rr}
141000&1387670013&214907&36549769&262739&101913672&304010&223359633\\
156192&11690215&220732&41683225&267571&112218385&308335&241306198\\
166025&12277818&226395&47280139&272333&123281455&312616&260205251\\
174508&14524869&231916&53384831&277028&135056673&316857&151140198\\
182220&17226811&237310&60013695&281662&147667060&321058&309044412\\
189405&20310576&242588&67175619&286237&161044938&325222&334449646\\
196195&23767825&247762&74930573&290756&175253568&329349&361268976\\
202674&27616197&252840&83277727&295223&190376432&333441&389718957\\
208898&31870398&257830&92261390&299640&206383338&337500&419889923
\end{array}
\]

At step \(t\) take the unused row maximizing the weighted sum, with weights \(w_i^*\), of its sums starting at column \(t\) over lengths \((p_i-1)t\). Give the last entry fractional weight as necessary and extend the row by zeros. Break ties by row index. Prefix sums give the complexity stated above.

Put \(N=\sum_i w_i^*(p_i-1)\), so \(10^5N=999999999950974\), and \(w_i=w_i^*/N\). The score divided by \(Nt\) of the row equal to one strictly before integer cutoff \(x\) and zero thereafter is
\[
 u_x(t)=\phi(x/t),\qquad
 \phi(z)=\sum_i w_i(\min(z,p_i)-1)_+.
\]
A row is the sum of such rows with coefficients \(S(d)-S(d+1)\) at \(x=d+1\), \(1\le d\le n\), taking \(S(n+1)=0\). Thus every normalized score decreases weakly with time. So do the winning scores \(H_t\). At \(k=1\) each score is between \(\phi(2)\) times the first entry and that entry, and \(\rho\phi(2)>1\).

Set \(q_i=\phi(p_i)\), \(\lambda_i=\sum_{\ell>i}w_\ell\) (the slope to the right), \(B_i=1+(p_i-1)/q_i\) for \(1\le i<m\), \(B=B_1\) and \(h=1/B\). The \(B_i\) increase and are less than \(r\). For every interior knot,
\[
 q_i(r-B_i)\le c p_i\lambda_i,\qquad
 \phi(p_i z)\ge q_i+(1-q_i)\phi(z)\quad(z\ge1).                 \tag{1}
\]
The first test is rational, and the second needs only \(z=p_0,\ldots,p_m\) by concavity of the left side between knots of the right side and saturation thereafter.

**Choice of coefficients.** For the design step only, replace \(c\) in the first inequality of (1) by positive bounds \(c'_i\). Substituting \(\lambda_i=(q_{i+1}-q_i)/(p_{i+1}-p_i)\) gives
\[
 q_i\le \frac{c'_i p_i q_{i+1}+(p_{i+1}-p_i)(p_i-1)}
                  {c'_i p_i+(r-1)(p_{i+1}-p_i)} .
\]
The right side increases with \(q_{i+1}\), so equality backwards from \(q_m=1\) gives the componentwise largest ordinates subject to these inequalities alone. This also maximizes the area \(\int_0^1\phi(1/y)\,dy\) in that relaxation. Here take \(c'_i=c-10^{-7}-.02\mathbf 1_{p_i\ge 3.15}\), \(p_1=1.41\), and round
\(p_1+(r-p_1)((i-1)/35)^{18/25}\) down to \(10^{-5}\) for \(2\le i\le36\). Compute the slopes at equality, including the first slope \(q_1/(p_1-1)\) and the last slope zero. Round their successive drops times \(10^{10}\) to the nearest integer, halves up. This gives the table. The smaller bounds near the last knot are chosen to control charges at short integer times, when a single comparison can span several knots. The certificate checks (1) with the common \(c\) after normalizing the integer weights. This optimization concerns fixed knots and the first inequalities only.

## 2. Comparison lemma

Fix \(K=k+1\ge3\). The auxiliary quantities in the proof may depend on \(K\). Take \(a\le m_a\le\min(ra,K)\), \(m_1\le B\), and put \(D_1=D_{k+1}=0\),
\[
 D_a=\rho\max_{1\le l<m}
 \frac{q_l(m_a-B_l a)_+}{\phi(p_l a/(a-1))-q_l}\qquad(2\le a\le k).
\]
All denominators are positive. For a nondecreasing \(V\) with \(V_0=0\), and ceilings \(Z_i\ge K\), possibly infinite, put
\[
 A_i(t)=(\min(V_t,Z_i)-i)_+,\qquad W_{it}=A_i(t)-A_i(t-1)
\]
for \(i\le k\), and zero for \(i>k\). It suffices to show
\[
 \sum_{t\le k} W_{it}u_x(t)\ge x-i\quad (1\le i<x\le K,\ i,x\text{ integers}),       \tag{2}
\]
\[
 \sum_{i=1}^k A_i(T)+\sum_{a\le T}(m_a-V_T)_++D_{T+1}
 \le \rho\sum_{a\le T}(m_a-a)\qquad(1\le T\le k).                                  \tag{3}
\]

To prove this, consider the row at greedy position \(a\) and benchmark position \(i\), with normalized scores \(U_t\), benchmark reward \(P\) and greedy reward \(R_a\). Write
\(C_a=\rho(m_a-a)-(m_a-i-A_i(a))_+\) through \(k\), and set \(C_a=D_a=0\) after \(k\). We claim
\[
 P+C_a U_a\le \rho R_a+\sum_{t\le\min(a,k)}W_{it}U_t+D_a(U_{a-1}-U_a),            \tag{4}
\]
omitting the last summand for \(a=1\).

Use linearity to take a unit row, \(X=\min(x,K)\), \(P=(X-i)_+\), \(R_a=(X-a)_+\). When \(a\ge X\) the coefficient term on the left vanishes, and (2) at \(X\) suffices if \(i<X\), since \(u_X\le u_x\) and \(u_X\) vanishes from \(X\) on. For \(a\ge X\) and \(i\ge X\), both terms on the left vanish. For \(a\le k\) allow real \(x\ge a\) for interpolation. At \(x=p_l a\), (1) and (2) at cutoff \(a\) give
\[
 \sum_{t\le a} W_{it} u_x(t)\ge q_l A_i(a)+(1-q_l)(a-i)_+ .
\]
The second term is zero when \(i\ge a\). Adding \(q_l(m_a-i-A_i(a))_+\) covers
\(q_l(m_a-i)_++(1-q_l)(a-i)_+\). Put \(d=X-a-q_l(m_a-a)\). Since \(m_a\le K\),
\((-d)_+=q_l(m_a-B_l a)_+\). The \(D_a\) term covers \(\rho(-d)_+\), also at \(a=1\) by the first cap. The remaining \(\rho d_+\) suffices since
\[
 (X-i)_+\le q_l(m_a-i)_++(1-q_l)(a-i)_++d_+
\]
by convexity and the unit Lipschitz bound. For \(x\ge ra\) use the same argument with \(q_l=1\) and \(d=X-m_a\ge0\).

Between adjacent knots, starting at \(x=a\), the right side minus the left of (4) is concave with either formula \(X=x\) or \(X=K\) fixed, since the current score is affine and earlier scores are concave. On an interval straddling \(K\) extend \(X=x\) to its right endpoint first. This preserves the inequality there because \(\rho(X-a)-(X-i)_+\) increases for \(X\ge a\). Concavity gives (4) through \(K\), then the constant formula gives it to the right.

Write \(i_a\) for the benchmark position of the row chosen at \(a\), and \(L_t=\sum_{a\ge t}W_{i_a t}\). Compared with \(\sum_i A_i(T)\), every row selected at \(a\le T\) saves \(A_{i_a}(T)-A_{i_a}(a)\) from the cumulative costs \(\sum_{t\le T} L_t\). Adding this saving to \(C_a\) yields at least
\[
 \rho(m_a-a)-(m_a-i_a-A_{i_a}(T))_+
 \ \ge\ \rho(m_a-a)-(m_a-V_T)_+ .
\]
The first bound uses the unit Lipschitz property of the positive part. The second uses \(m_a\le K\le Z_{i_a}\) for \(i_a\le k\), and \(m_a\le i_a\) otherwise. Hence (3) implies
\[
 \sum_{t\le T} L_t+D_{T+1}\le\sum_{a\le T} C_a.
\]
Multiply by \(H_T-H_{T+1}\), setting \(H_{k+1}=0\), and sum. The result pays for \(\sum_{t\le k}L_t H_t+\sum_{a=2}^k D_a(H_{a-1}-H_a)\) out of \(\sum_{a\le k} C_a H_a\). Each score in a comparison is bounded by the winning score then, and for the row chosen at \(a\), \(U_{a-1}-U_a\le H_{a-1}-H_a\). Summing (4) proves the lemma.

## 3. Short prefixes and caps

Use \(G=10^6\), writing \([z]=\lfloor Gz\rfloor/G\). Take \(v_0=0,\ v_1=2.885\), and \(v_t=s(t+1/2)+\eta_t\) for \(t\ge2\), where \(\eta_t=.04,.016,.005,0\) respectively for \(2\le t\le6,\ 7\le t\le17,\ 18\le t\le32,\ t\ge33\). Write \(T_0=166,\ K_0=564\). Starting from \(\widehat m_1=[B]\), for \(1\le t\le T_0\) use
\[
 Q_t=\rho\sum_{a\le t}(\widehat m_a-a)-
 \sum_{i\ge1}(v_t-i)_+-\sum_{a\le t}(\widehat m_a-v_t)_+ ,
\]
\[
 \widehat m_{t+1}=\left[\min\left(r(t+1),\min_{1\le l<m}
 \left(B_l(t+1)+\frac{Q_t(\phi(p_l(t+1)/t)-q_l)}{\rho q_l}\right)\right)\right].
\]
Thereafter put \(\widehat m_a=ra\). For every horizon take \(m_a=\min(K,\widehat m_a)\). Exact checks give increasing untruncated caps in range, \(\widehat m_{T_0+1}=r(T_0+1)\), \(Q_t\ge0\) and
\[
 \mathcal L=\sum_{a\ge1}(ra-\widehat m_a)=65.820501,\qquad
 \sum_{t<x}(v_t-v_{t-1})u_x(t)-x\ge .005478\quad(3\le x\le T_0+1).
 \tag{5}
\]
In particular \(Q_t\) covers \(D_{t+1}\) for the untruncated caps. Also \((v_1-1)\phi(2)>1\).

## 4. Large horizons

Suppose \(K\ge K_0\). We first construct a continuous comparison amount \(f\). Define
\[
 M(y)=\min(ry,1),\quad J_0(y)=\rho c y\min\left(y,\frac{(1-By)_+}{r-B}\right),
\]
\[
 G_0(y,v)=(\rho-1)\int_0^y M(u)\,du-\rho y^2/2+yv-(1+j)v^2/2-J_0(y).
\]
Start with \(f(y)=sy\) through \(j\). Take \(b=.509808\), the first millionth above \(h\) with \(G_0(b,1)>0\). Split each of \([j,h],[h,b]\) into 16 equal parts. At each right endpoint \(y\), set \(f(y)\) to the largest multiple of \(1/G\) in \([1/2,1]\) with \(G_0(y,f(y))>0\). Interpolate linearly. At these endpoints the surplus decreases in \(v\in[1/2,1]\), since \(y\le b<(1+j)/2\). The checks give \(f(b)=1\), strict increase, \(f(y)\le M(y)\), and \(f(y)/y\) increasing weakly through \(h\) then decreasing weakly to \(b\).

### Allocation of the tail

Write \(U(y)=\phi(1/y)\), \(U(0)=1\), \(a_0=sj\), and set
\[
 E(t)=\int_0^t(1-U(f^{-1}(v)))\,dv,\quad
 \mathcal H(t)=\int_0^t v\,dE(v),\quad
 J(y)=\int_y^1 \rho(1-u)U(u)\,du .
\]
The inverse uses only the part through \(b\). Both \(E,\mathcal H\) vanish up to \(a_0\) and increase strictly thereafter. Exact integral bounds below give
\[
 s\sum_{l=1}^m w_l\log p_l-1\ge .000214,\qquad
 \delta=J(b)-\mathcal H(1)\ge .000207.                                  \tag{6}
\]
For \(b<y\le1\) define
\[
 \alpha(y)=\mathcal H^{-1}\big(\min(J(y),\mathcal H(1))\big),
 \qquad f'(y)=\rho(1-y)/\alpha(y),
\]
using the inverse on \([a_0,1]\) and continuing \(f\) continuously. The nonincreasing \(\alpha\) starts at 1. A position \(i\in[0,1]\) receives increments of \(f\) from \(f=i\) through \(b\), then only while \(i\le\alpha(y)\). At cutoff 1 the tail value it receives is
\[
 \delta+\int_{\mathcal H(i)}^{\mathcal H(1)}
       \frac{dv}{\mathcal H^{-1}(v)}=\delta+E(1)-E(i).
\]
Indeed use \(v=J(y)\) and \(d\mathcal H(t)=t\,dE(t)\). This loses exactly \(E(i)\) from the full tail. The initial part omitted has value \(i-E(i)\). Thus total loss from restricting to this position is \(i\), and at every smaller cutoff the loss only decreases. The full value at cutoff 1 equals \(1+\delta\). The average demand on the tail is \(\int_0^1(E(1)-E(i))\,di=\mathcal H(1)\). The total value available on the tail is at most \(J(b)\), since delayed spending cannot increase value under decreasing \(U\). The minimum surplus cannot exceed its average \(\delta\), proving optimality for this endpoint with the initial allocation fixed and no carry.

### Budget

Set \(C(y)=f(y)^2/2\) through \(b\), then \(C(y)=1/2+\int_b^y\rho(1-u)\,du\). We have
\[
 C(y)+\int_0^y (M(u)-f(y))_+\,du+J_0(y)
 \le \rho\int_0^y(M(u)-u)\,du.                                      \tag{7}
\]
Through \(b\), writing \(v=f(y)\le M(y)\), one has \(\int_0^y (M(u)-v)_+\,du=\int_0^y M(u)\,du-yv+jv^2/2\). Thus the surplus is \(G_0(y,v)\). Up to \(j\) it is proportional to \(y^2\). On a piece of slope \(P\) between \(j\) and \(h\) the second derivative is
\(-\rho+2P-(1+j)P^2+2\rho c B/(r-B)<0\) by direct checks. From \(h\) through \(b\) the expression is jointly concave in \(y,v\) since \(\rho(1+j)>1\). Hence endpoint tests suffice. Past \(b\) both sides have derivative \(\rho(1-y)\).

Use \(V_0=0,\ V_t=\max(v_t,K f((t+1/2)/K))\) for \(1\le t\le T_0\), and \(V_t=K f((t+1/2)/K)\) thereafter. Through \(T_0\) this equals \(v_t\), since \(K_0 j>T_0+1/2\). The sequence is nondecreasing because the short-prefix amounts increase and \(\eta_t=0\) from 33 on. For position \(i\le k\) use \(Z_i=K f(y_i)\), where \(y_i\) is the last time in \([b,1]\) with \(i/K\le\alpha(y_i)\), setting \(\alpha(b)=1\). Thus \(Z_i\ge K\). The short-prefix checks prove (3) for \(T\le T_0\) since \(r(T_0+1)\le K_0\) and \(v_{T_0}<K_0\).

For \(T>T_0\), put \(y=(T+1/2)/K,\ v=f(y)\). We have \(D_{T+1}\le K^2 J_0(y)\). Indeed \(p_l(T+1)/T\le p_{l+1}\) for every interior knot, so the denominator in \(D_{T+1}\) is \(p_l\lambda_l/T\). By (1) each charge is at most
\[
 \rho c T\min\left(T+1,\frac{(K-B_l(T+1))_+}{r-B_l}\right).
\]
Use \(T(T+1)\le (Ky)^2\) before \(j\). Thereafter use \(T\le Ky\le T+1\) and monotonic decrease of \((1-u y)_+/(r-u)\) in \(u<r\) for \(y\ge j\). The final charge vanishes by definition.

The arithmetic progression through \(Kv\le K\) has cost at most \((Kv)^2/2-Kv/2+1/8\), since the fractional part times its complement is at most \(1/4\). Above \(K\), start with \(K(K-1)/2\) and pay each further increment \(Kf'(u)\,du\) to at most \(K\alpha(u)\) positions. Consequently
\[
 \sum_i A_i(T)\le K^2 C(y)-K\min(v,1)/2+1/8.
\]
The function \(\rho(\min(rt,K)-t)-(\min(rt,K)-Kv)_+\) is concave as the minimum of two concave functions. Its sum on \(1,\ldots,T\) dominates the integral over \([1/2,T+1/2]\). Missing the first half-cell costs at most \(\rho(r-1)/8\), and replacing \(\min(ra,K)\) by the actual caps loses at most \(\rho\mathcal L\). All errors fit since
\[
 \rho(\mathcal L+(r-1)/8)+1/8 < s(T_0+1/2)/2\le K\min(v,1)/2.
\]
For the last inequality use \(f(y)=sy\) up to \(j\), monotonicity afterwards and \(Kj\ge T_0+1/2\). This proves (3) from (7).

### Mass for every continuous cutoff

Put \(g(y)=f(y)/y\). It continues decreasing past \(b\). For \(y\ge .6\) we have \(\rho y(1-y)\le .24\rho<a_0\le\alpha(y)\). For \(b<y\le .6\) we have \(\alpha(y)\ge .6\) because \(f(.32)\ge .6\) and
\[
 \mathcal H(.6)\le .6(.6-a_0)(1-\phi(25/8))
 <.03\rho\,\phi(10/7)\le J(.6),
\]
where the final bound uses only \([.6,.7]\). Thus \(yf'(y)\le 1\le f(y)\) in both ranges.

For \(0<z\le1\) integration by parts gives
\[
 I(z)=\int_0^1 f'(zu)\phi(1/u)\,du
   =\sum_{l=0}^{m-1}\lambda_l
      \int_{z/p_{l+1}}^{z/p_l}\frac{f(y)}{y^2}\,dy,\qquad
 zI'(z)=\lambda_0 g(z)-\sum_{l=1}^m w_l g(z/p_l).
\]
If \(g(z)\ge s\), all earlier ratios are at least \(s\) so \(I(z)\ge I(j)\). Otherwise \(g\) is on its decreasing part, and for every \(z'\ge z\) all earlier ratios dominate \(g(z')\). Hence \(I\) is nonincreasing from \(z\) on. By (6) and the allocation,
\[
 I(z)\ge \min(I(j),I(1))=\min\left(s\sum_lw_l\log p_l,1+\delta\right)
 \ge 1.000207.
\]
With \(z=x/K\), the value of \(K f'(y)\,dy\) under \(\phi(z/y)\) is \(xI(z)\). Restricting to \(i/K\le f(y)\le Z_i/K\) loses at most \(i\) by the allocation calculation.

For the exact bounds in (6), split at all changes of formula. For \(f(y)=A+My\), \(U(y)=e+\lambda/y\), integrate \(M(A+My)(1-e-\lambda/y)\) on the pieces of \([j,b]\) for \(\mathcal H(1)\), and \(\rho(1-y)(e+\lambda/y)\) on \([b,1]\) for \(J(b)\). For any logarithm \(\log t,\ t\ge1\), put \(z=(t-1)/(t+1)\). Integrating a geometric series gives a lower bound \(2\sum_{d=0}^{19} z^{2d+1}/(2d+1)\) with error at most \(2z^{41}/(41(1-z^2))\). Use the appropriate bound for each coefficient sign. The checks give \(J(b)\ge .077753\) and \(\mathcal H(1)\le .077547\). The bound on \(\delta\) in (6) uses their difference before decimal rounding.

### Rounding in time

For \(x=2\) use \((v_1-1)\phi(2)>1\). For \(3\le x\le T_0+1\) use (5), since only times through \(T_0\) contribute, no ceiling is reached and at most \(i\) units are removed. For larger \(x\), first take the midpoint formula \(K f((t+1/2)/K)\) throughout \(1\le t\le k\). Raising these amounts at short prefixes to \(v_t\) can only improve (2) by partial summation against the nonincreasing scores.

The midpoint increments of \(A_i\) round the restricted continuous measure to nearest integer time \(t\) in the variable \(Ky\), with time zero assigned to 1. The initial half-cell has no error since the score equals one there and at 1. The final half-cell is assigned to \(K\) with value zero. For \(U_x(t)=\phi(x/t)\) extended by 1 to \(t\le0\), its Lipschitz constant is \(M_0/x\), where \(M_0=\max_l\lambda_{l-1}p_l^2\). The total positive variation of \(U_x'\) is \(J_1/x\), where \(J_1=\sum_l w_l p_l^2\). Indeed the derivative starts and ends at zero and its only decreases are jumps of size \(w_l p_l^2/x\) at \(x/p_l\).

Let \(P_1,\ldots,P_d\) be the successive slopes of \(f\) up to \(b\). Put
\[
 P=\max\{\max_i P_i,\rho(1-b)/a_0\},\qquad
 R_+=P_1+\sum_{i=2}^d(P_i-P_{i-1})_+
                +\rho(1-b)(1/a_0-1).
\]
The last initial slope is at least \(\rho(1-b)\). The tail derivative is a product of the decreasing \(\rho(1-y)\) and the increasing \(1/\alpha(y)\), whose total rise is \(1/a_0-1\). This bounds the positive variation of the density \(f'(t/K)\) extended by zero by \(R_+\), hence its variation by \(2R_+\). Restriction to any interval does not increase that bound, since the discarded portions already account for at least the jumps to and from zero.

On a unit cell centered at \(t\), split the density into its central value and the difference from that value, taking right limits. For constant unit density, the integral minus the rounded value is
\[
 \int_0^{1/2}(1/2-u)\big(U_x'(t+u)-U_x'(t-u)\big)\,du ,
\]
bounded above by \(1/8\) times the positive variation of \(U_x'\) there. For the difference use the variation of the density on each half-cell, the Lipschitz bound and the integral \(1/8\) of distance from the center on a half-cell. The loss over all cells is at most
\[
 \frac{P J_1+2R_+ M_0}{8x}\le \frac{5.669312}{x}<.000207 x .
\]
This proves (2) for large horizons.

## 5. A discrete allocation and the remaining horizons

For \(3\le K<K_0\) use the same caps. Initially use no ceilings. For each \(1\le t\le k\) choose the largest grid value \(z_t\in[t,2K]\) satisfying
\[
 \sum_{i=1}^k(z_t-i)_++\sum_{a\le t}(m_a-z_t)_+
 \le \rho\sum_{a\le t}(m_a-a)-D_{t+1}.                                  \tag{8}
\]
The left side is nondecreasing above \(t\) because its first sum has right slope at least \(t\) and its second has slope at least \(-t\). Test the lower endpoint and bisect, or solve directly on \(z\ge K\) where the left side is \(kz-kK/2\). Then put \(F_t=\min_{t\le u\le k}z_u,\ F_0=0\). This preserves (8) since \(F_t\ge t\). With \(l=\#\{a\le t:m_a\le z\}\), \(n_0=\min(k,\lfloor z\rfloor)\) and \(M_t=\sum_{a\le t}m_a\), the left side at \(z\) is
\[
 n_0 z-n_0(n_0+1)/2+M_t-M_l-(t-l)z.
\]
The checks give \(F_1\ge v_1,\ F_k\ge K\).

Regard each increment \(F_t-F_{t-1}\) as an interval of mass valued at \(u_K(t)\) per unit. Let \(E_i\) be the integral of \(1-u_K(t)\) on the first \(i\) units, for \(1\le i\le K\). Keep the first \(K\) units of mass unchanged. For position \(i\), omitting the first \(i\) units then gives endpoint value \(K-i-(E_K-E_i)\). The available total weight above \(K\) at step \(t\) is \(k e_t\), where \(e_t=(F_t-\max(F_{t-1},K))_+\). Put
\[
 \Delta=\frac{\sum_t k e_t u_K(t)-\sum_{i=1}^k(E_K-E_i)}{k},\qquad
 d_i=E_K-E_i+\Delta .
\]
All checks give \(\Delta\ge .005626\). The targets \(d_i\) decrease weakly. For each \(t\), let \(l_t\) be the least nonnegative level solving
\[
 \sum_{i=1}^k\min(l_t,d_i)=\sum_{u\le t} k e_u u_K(u),\qquad l_0=0.
\]
The levels increase weakly to \(d_1\). They can be found by subtracting the smallest targets until the remaining total divided by the remaining count does not exceed the smallest remaining target. Define
\[
 V_t-V_{t-1}=\min(F_t,K)-\min(F_{t-1},K)
              +\frac{l_t-l_{t-1}}{u_K(t)} .
\]
Here \(u_K(t)>0\) through \(k\). Above \(K\), let position \(i\) stop at level \(d_i\), by taking
\[
 Z_i=K+\sum_t\frac{\min(l_t,d_i)-\min(l_{t-1},d_i)}{u_K(t)}.
\]
Since the level is monotone, this is a single ceiling, including a partial final increment if needed. Subtracting the two successive level equations shows that the increment above \(K\) costs exactly \(k e_t\) across the positions. Each of their level increments is at most \(l_t-l_{t-1}\), so the common weight increment above \(K\) is at least \(e_t\). Hence \(V_t\ge F_t\) and (8) implies (3).

Relative to full \(V\), position \(i\) omits endpoint value \(i-E_i\) at the start and \(d_1-d_i=E_i-E_1\) at the end. The two losses sum to at most \(i\) and only decrease at smaller cutoffs. Thus for (2) it suffices to test
\[
 \sum_{t<x}(V_t-V_{t-1})u_x(t)-x\ge0\qquad(3\le x\le K).
\]
At \(x=2\) use \(V_1\ge v_1\) and \(Z_1\ge K\). Each position receives tail value \(d_i\), so its endpoint surplus is exactly \(\Delta\). This is the largest common additive endpoint surplus for these fixed initial payments and tail budgets, since \(\Delta\) is the average available surplus.

**Exact checks.** The endpoint calculation uses common denominator \(G(10^5N)\operatorname{lcm}(1,\dots,K)\) for the values of the original grid increments. The level computation keeps the further count divisors exactly. In the last cutoff tests, round each full common increment and each score separately down to \(10^{-8}\) before multiplication. These are nonnegative, giving lower bounds. The verification covers 158,202 prefix budgets, and the smallest lower bound on the cutoff surplus is at \((K,x)=(27,8)\) and exceeds .00548. This completes the proof.

Run [verify.py](verify.py) with Python 3.9 or newer, for instance with the command shown below. Its companion [data.py](data.py) constructs the knots, integer score coefficients and comparison profile. These checks use rational and integer arithmetic throughout, require no optimizer, and keep all failures active under Python optimization.

The supplementary [audit.py](audit.py) reads the printed score table. It rechecks the integrals by integration by parts and a second logarithm series, and computes the charge coefficients from the window lengths. For \(K=3,4,5,8,27,51,75\) it inverts the budget at breakpoints, allocates each payment directly, and checks (2) for every position and cutoff and (3) for every prefix. For the first four of these horizons it also checks (4) on all position pairs through \(K\) and all distinct integer cutoff ranges.

```sh
python3 -B -O verify.py
python3 -B -O audit.py
```
