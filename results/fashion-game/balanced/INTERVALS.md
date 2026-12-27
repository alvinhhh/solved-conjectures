# The defect immediately below every reciprocal density

Use the count-matrix convention and defect \(D_k(m,s)\) of [The first color saving](PROOF.md). This supplement extends its power law (13) to the other intervals in (5).

Fix an integer \(p\ge2\) and \(\epsilon\in\{0,1\}\). Write
\[
 r=p(p+1),\quad
 \kappa=\frac{\epsilon}{2}+\frac1p,\quad
 a=\frac1p,\quad b=\frac1{r-1},\quad z=a+b,\quad
 \gamma=\epsilon+z,
\]
\[
 L=(p-1)(r-2),\qquad B=p(r-1),\qquad
 \alpha=\log_L B,\qquad \beta=1/\alpha.
\]
For all positive integers \(m,s,k\) in the interval
\[
 \frac{\epsilon}{2}+\frac1{p+1}\ \le\ \frac km\ <\ \kappa,
 \qquad\delta=\kappa-k/m,
\]
one has
\[
 \boxed{\displaystyle
 D_k(m,s)=\frac{s}{\gamma}+
 \Theta_p\!\left(1+s\,\delta^\beta\right).} \tag{A}
\]
The constants may depend on \(p\) only. In particular, as \(s\to\infty\) and \(k/m\) tends to \(\kappa\) from below, \(D_k(m,s)/s\to 1/\gamma\) along **every** such sequence. For example the left limits at \(3/4\) and \(5/6\) are \(76/99\) and \(33/47\), respectively.

There is a genuine jump. At \(k/m=\kappa\) the corresponding limit, along multiples of \(2p\) for \(m\), is \(1/(\epsilon+1/(p-1))<1/\gamma\), except that \((\epsilon,p)=(1,2)\) gives zero at \(k=m\). For \(\epsilon=0\) this is the known divisible case. For \(\epsilon=1,\ p\ge3\), the earlier [pair-and-block result, Theorem 3](../PROOF.md) at this endpoint gives \(\lceil(p-1)s/p\rceil\). The new assertion here concerns approach from strictly below. When \(p=2,\epsilon=1\), (A) reduces to the \(10/17\) bound and matching exponent in (13).

## A rounded construction

For \(j\ge0\) set
\[
 S_j=\frac{L^j-1}{L-1},\qquad
 b_j=\frac{(p-1)S_j}{1+(p-1)(r-1)S_j},\qquad
 n_0=1,\quad n_{j+1}=Bn_j+p+1,\quad M_j=rn_j.
\]
Take \(h\) to be the smallest multiple of \(p\) at least
\(s/(\epsilon+a+b_j)\). A block of \(M_j\) rows can be colored with at most \(\kappa M_j-1\) colors at this cap. If \(\epsilon=1\) and \(h\ge s\), ordinary pairing suffices. Otherwise reserve \(\epsilon h\) vertices per row for pairs, and set
\[
 u=h/p,\qquad v=s-\epsilon h-u,\qquad \Delta=h-(r-1)v.
\]
For \(v\le0\) the residual counts fit in uniform groups of \(p+1\). Assume \(v>0\). The cap inequality is equivalent to \(v/h\le b_j\), giving \(\Delta>0\) and \((p-1)S_j\Delta\ge v\).

Starting with \(D_0=0\), let
\[
 D_{i+1}=\min\{v,(p-1)(\Delta+(r-2)D_i)\}.
\]
Before truncation this gives \(D_i=(p-1)S_i\Delta\), so \(D_j=v\). As in the construction of (9), a level-\(i\) block on \(n_i\) rows has one pending count \(v-D_i\). At level zero reserve \(u\) vertices for eventual grouping in sets of \(p+1\). At the next level take \(B\) existing blocks and \(p+1\) new rows. Use a fresh color with counts
\[
 u+D_{i+1},\quad
 \underbrace{u-t,\ldots,u-t}_{p\ \mathrm{times}},\qquad
 t=\left\lceil D_{i+1}/(p-1)\right\rceil.
\]
The \(p\) largest counts sum to at most \(pu=h\). Also \(t\le v\le h/(r-1)<u\). Each of the \(p\) new residuals \(v+t\) is joined in its own color to \(r-1\) of the earlier pending counts. These use all \(B\) earlier blocks. Their defects are at most
\[
 v+t+(r-2)(v-D_i)\ \le\ h
\]
since \(t\le\Delta+(r-2)D_i\). The first new row carries the pending count \(v-D_{i+1}\). If all pending counts vanish early, the same construction still works with zero entries discarded.

Take \(r\) copies at the final level. The \(rB^j\) initial rows can now be grouped in sets of \(p+1\), and pairing if needed covers every row. There are at most
\[
 \frac{\epsilon M_j}{2}+\frac{M_j}{p+1}+\frac{M_j-r}{r}
 =\kappa M_j-1
\]
colors. This proves the block assertion.

To allow arbitrary \(m\), take \(K=1+2p(2p+1)\) and use the largest \(j\ge0\) with \(K\delta M_j\le1\). If there is none, \(\delta>1/(Kr)\) and the crude bound \(D_k\le ps\) from grouping whole parts suffices for (A). Otherwise \(\delta m\ge1/(2p)\), so \(\lceil\delta m+2p\rceil\le K\delta m\) disjoint blocks fit. Color the remaining rows in blocks of \(2p\) at density \(\kappa\), leaving fewer than \(2p\) private rows. Indeed, use pairs if \(\epsilon=1\) and groups of \(p\) for the remainder, with \((p-1)(s-\epsilon h)\le h\) since \(a+b_j<1/(p-1)\). When \(\epsilon=1,h\ge s\), ordinary pairs suffice throughout. Private padding costs less than \(2p\) extra colors, so the total is at most \(k\).

Now \(M_j=\Theta_p(B^j)\), so maximality gives \(L^{-j}=O_p(\delta^\beta)\). Since \(b-b_j=O_p(L^{-j})\) and rounding costs less than \(p\), the upper bound of (A) follows.

## A lower bound with the same exponent

The case \(p=2,\epsilon=1\) already follows from (13). Below we include \(p=2,\epsilon=0\), and use \(p\ge3\) whenever \(\epsilon=1\).

By (5), \(D=D_k(m,s)>s/\gamma\) strictly. Rationality of \(1/\gamma\) gives a positive lower bound depending only on \(p\) for \(D-s/\gamma\). Put
\[
 \eta=\gamma-s/D,\qquad R=z-\eta,\qquad C=1+b,\qquad T=C/p=(p+1)b .
\]
It suffices to prove, for all sufficiently small \(\eta>0\) depending on \(p\), that
\[
 \delta=O_p(\eta^\alpha). \tag{B}
\]
Indeed \(D-s/\gamma=D\eta/\gamma\), and larger \(\eta\) are harmless since \(\delta\le1\). Use cap one and rows of sum \(\epsilon+R\).

### The weight on the residual interval

The starting weight at \(\eta=0\), in units with column bound \(C\), is
\[
 f(x)=x-\frac1{p+1}\min\{(x-b)_+,a-b\}\qquad(x\ge0).
\]
It satisfies \(f(x)+f(z-x)=T\) on \([0,z]\). For support \(n\ge p+1\), the weight bound \(C\) follows as in (5), with equality possible only for all \(p+1\) entries equal to \(a\) or all \(r\) entries equal to \(b\). To see this directly, the minimum \(u\) is at most \(a\). For \(u\le b\) equality forces all entries equal to \(b\). Otherwise equality requires \(n=p+1\), full defect one and each deduction exactly \((u-b)/(p+1)\), forcing \(u=a\).

Choose a constant \(c\) with
\[
 \frac{p-1}{p}<c<\min\left\{\frac p{p+1},\frac1\alpha\right\}.
\]
This is possible because \(1<\alpha<p/(p-1)\). Indeed
\((B/L)^{p-1}<( \exp(1+1/(p+2)))<4\le L\), using \(r-2=(p-1)(p+2)\).

Take a small fixed \(\tau>0\) depending only on \(p\), and then \(0<\eta\le\tau^2\) sufficiently small. Put
\[
 d=\frac{p\eta}{L-1},\quad
 P(t)=\int_0^t\min\{1,(x/\tau)^{\alpha-1}\}\,dx,\quad
 Q(t)=P(t+d)-P(d),\quad
 V(t)=(r-1)Q(t/(r-2)).
\]
The increasing convex functions \(P,Q\) vanish at zero, lie between \(t-\tau\) and \(t\), and satisfy
\[
 P(Lt)\le B P(t),\qquad tQ'(t)\le\alpha Q(t).
\]
The first inequality follows by scaling the integrand. For the second integrate \(Q'(u)\ge(u/t)^{\alpha-1}Q'(t)\) from zero to \(t\). In particular \(V\) satisfies the same derivative inequality as \(Q\).

Set \(\ell=1+b/2,\ t_0=(r-1)(r-2)\tau,\ t_1=R/2-b\), and take \(\tau\) small enough that \(0<t_0<t_1\). Define
\[
 A(t)=\max\{Q(t),\ell t-(\ell-1)b\}\quad(0\le t\le b),\qquad
 J(t)=\min\{V(t),ct\}\quad(0\le t\le t_0).
\]
Extend \(J\) linearly from \((t_0,ct_0)\) to \((t_1,T/2-b)\). The definitions agree at \(t_0\), since \(V(t)\ge t\) for \(t\ge t_0\). The extension slope tends to \(p/(p+1)\) as \(\tau\to0\) with \(0<\eta\le\tau^2\), so it lies between \(c\) and one. The first piece is also increasing and 1-Lipschitz since the \(V\)-branch has slope at most \(\alpha c<1\) wherever it is used.

On \([0,R]\) use
\[
 W(x)=
 \begin{cases}
 b-A(b-x)&0\le x\le b,\\
 b+J(x-b)&b\le x\le R/2,\\
 T-W(R-x)&R/2\le x\le R.
 \end{cases} \tag{C}
\]
This is continuous and increasing. It converges uniformly to \(f\) on the indicated interval as \(\tau\to0,\ 0<\eta\le\tau^2\). On \([0,b]\) the difference is at most \(\tau\), the first piece of \(J\) has length \(O_p(\tau)\), its extension converges to the line of slope \(p/(p+1)\), and reflection changes the argument by \(\eta\). On \([0,b]\) the weight is concave and \(x\le W(x)\le\ell x\). It is 1-Lipschitz on \([b/2,2R/3]\), since \(A(t)=Q(t)\) for \(t\le b/2\) when \(\tau\) is small and \(R/3>b/2\).

The weight is subadditive for sums up to \(R\). As in (12), take \(x\le y\le w\) summing to \(R\) and show that their weights sum to at least \(T\). When \(x+y\le b\) use concavity up to \(b\) and reflection. When \(x+y>b\) but \(x\le b\), use \(y>b/2,\ x+y\le2R/3\) and \(W(x+y)-W(y)\le x\le W(x)\). Finally if \(x>b\), all three lie between \(b\) and \(a\). Their sum of baseline weights is
\((pR+3b)/(p+1)=T+(b-p\eta)/(p+1)\), so uniform convergence gives the strict inequality for small \(\tau\).

### Extension when pairing is present

For \(\epsilon=0\), each row has weight at least \(T\) and supports \(n\le p\) have weight at most \(pT=C\). For \(\epsilon=1,\ p\ge3\), use the extension from (6) with a slight change of slope. Take \(d_0\) to be the \(d\) used there at \(z=a+b,\ A=1/p\), and let
\[
 \mu=\frac{1/2+1/p+2d_0}{1+R},\qquad
 W(x)=C\min\{1/2,\max\{1/p,\mu x-d_0\}\}\quad(R\le x\le1).
\]
On \([0,R]\) we have \(W(x)\ge C\mu x\), since \(C\mu<p/(p+1)\) strictly at \(\eta=0\), the slopes of \(f\) are at least \(p/(p+1)\), and near zero \(W(x)\ge x\). Reflection also gives \(W(x)-C\mu x\le T-C\mu R\). The weight on the extension converges uniformly to the preceding endpoint extension as \(R\to z\). Thus the proof of (6) applies to \(W/C\), replacing \(z\) by \(R\) and \(A\) by \(1/p\). In detail, a capped cell leaves at least \(R\). Without a capped cell use the linear lower bound on each entry, subtracting \(Cd_0\) for at most two large entries, with three such entries already sufficient if \(d_0>0\). Hence the row bound is \(C/2+T\). For \(3\le n\le p\) the all-small bound is \(nT\le C\), while the mixed bound (6) and the all-large bound \(\mu n/(n-1)-nd_0\) in units of \(C\) are strictly below one at \(\eta=0\) and remain so by continuity. Two-entry columns have weight at most \(C\). As \(\tau\to0\) the entire weight converges uniformly to the continuous limiting extension, which is bounded above by \(f\).

### Controlling the two critical support sizes

It remains to show a column bound \(C+O_p(\eta^\alpha)\) for \(n\ge p+1\). Only neighborhoods of the two equality configurations for \(f\) need be checked. Here are the details of this reduction. Everywhere \(W(x)\le\ell x\) for small \(\tau\), by the direct estimate up to \(b\) and uniform convergence to a function at most \(x\) for \(x\ge b\). Thus if the minimum entry \(u\) is sufficiently small the column has weight at most \(\ell(1+u)<C\). Otherwise \(n\le1+1/u\) is bounded in terms of \(p\), and the allowed vectors with such a minimum form compact sets in \([0,1]^n\). For any fixed small open neighborhoods of the two equality configurations the maximum baseline weight off them is strictly below \(C\). Uniform convergence gives the bound off them. Choose these neighborhoods first, with coordinate deviations less than \(\min\{b/4,(a-b)/8\}\). Then choose \(\tau\) sufficiently small for this and the preceding strict inequalities. Finally take \(\eta>0\) sufficiently small. All constants then depend only on \(p\).

**Support \(r\), near \(b\).** A positive deviation \(t\) contributes at most \(V(t)\) above \(b\), by (C) and \(V(t)\ge t\ge J(t)\) beyond \(t_0\). A negative deviation of magnitude \(u_i\) loses at least \(Q(u_i)\). If the positive deviations total \(U>0\), pad the list of negative magnitudes with zeros to \(r-1\) entries. The sum excluding its maximum is at least \(U\) by the defect condition. Its mean is at least \(U/(r-2)\). Jensen's inequality gives a total loss of at least \(V(U)\), covering the gains since \(V\) is convex and zero at zero. The column bound here is \(rb=C\).

**Support \(p+1\), near \(a\).** A positive deviation \(t\) contributes \(Q(t+\eta)\) above \(T-b=C/(p+1)\), by reflection. A nonpositive deviation of magnitude \(u\) contributes at most \(Q(\eta)-J((u-\eta)_+)\). If all entries are at most \(a\), the excess is at most \((p+1)Q(\eta)=O_p(\eta^\alpha)\). Otherwise write \(U\) for total positive deviation. By convexity the sum of positive contributions is at most \(Q(U+\eta)\) plus one \(Q(\eta)\) per additional positive entry. The list of negative magnitudes, padded by zeros to \(p\) numbers, has mean at least \(U/(p-1)\).

For a convex minorant of \(J\), let \(H\) agree with \(V\) until its derivative first reaches \(c\), and continue by the tangent of slope \(c\). Such a point exists since \(V'(0)<c\) for sufficiently small \(\eta\) and its eventual slope exceeds one. Then \(H\le V\) and \(H(t)\le ct\), so \(H\le J\) on the entire required interval. Jensen's inequality gives a loss of at least
\[
 pH\big((U/(p-1)-\eta)_+\big).
\]
It remains to bound \(Q(U+\eta)\) minus this quantity. For \(U\le(p-1)\eta\) use \(Q(p\eta)=O_p(\eta^\alpha)\). For \(v=U/(p-1)-\eta\ge0\) on the \(V\)-piece of \(H\), the identity
\[
 U+\eta+d=L\big(v/(r-2)+d\big)
\]
gives \(Q(U+\eta)-pV(v)\le(B-1)P(d)=O_p(\eta^\alpha)\) by the scaling inequality. On the linear continuation the loss has derivative \(pc/(p-1)>1\) with respect to \(U\), while the gain has derivative at most one. Hence the difference cannot increase. This proves the column estimate.

The row bound is \(\kappa C\) in either model. Deleting private colors and their rows when pairing is present now gives \(k/m\ge\kappa C/(C+O_p(\eta^\alpha))\), proving (B) and completing the proof of (A).


## Exact integer threshold below each endpoint

The following refinement determines the rounding in the smallest scale in (A). For each fixed \(p\) there are constants \(s_p\) and \(c_p>0\) such that the following holds for \(s\ge s_p\). Put
\[
 h_0=\lfloor s/\gamma\rfloor+1,\qquad
 u=\lfloor h_0/p\rfloor,\qquad e=h_0-pu,\qquad
 v=s-\epsilon h_0-u,\qquad F=h_0-(r-1)v+pe .
\]
Then
\[
 \boxed{\displaystyle
 D_k(m,s)=h_0+{\bf1}_{\,e>0,\ F\le1}
 \qquad\text{if}\qquad 0<\kappa-k/m\le c_p s^{-\alpha}.} \tag{D}
\]
Moreover the displayed defect is the smallest cap permitting \(k<\kappa m\) for some number of rows. For \(p=2\), (8) and (16) in the main proof give the full small-size corrections for both values of \(\epsilon\). An explicit sufficient range in (D) is
\[
 v\ge4(p+1)^2,\qquad 0<\kappa-k/m\le 1/(KM),
\]
with \(K\) as in the proof of (A) and \(M\) the size of the constructed block below. In particular the size condition for the obstruction can be checked directly from the input.

### Which residues need the extra unit?

Put \(G=p(r-1)\gamma=\epsilon p(r-1)+r-1+p\). In every period of \(G\) consecutive sufficiently large sizes, **exactly \((r-2)/2\)** sizes require the additional unit in (D). For example just below density \(5/6\), take \(p=3,\epsilon=1\). In the range of (D) the defect is
\[
 \left\lfloor\frac{33s}{47}\right\rfloor+1+
 {\bf1}_{s\bmod47\in\{7,24,27,37,44\}}.
\]
To enumerate the residues, take each \(1\le e\le p-1\) and each integer \(1-e\le F\le1\). There is one residue of \(u\) modulo \(r-1\) for which
\[
 v=\frac{pu+(p+1)e-F}{r-1}
\]
is integral, since \(\gcd(p,r-1)=1\). Set \(h=pu+e\) and \(s=\epsilon h+u+v\). Then
\[
 0<\gamma h-s=\frac{F+(p-1)e/p}{r-1}\le\gamma,
\]
so \(h=h_0\). Increasing \(u\) by \(r-1\) increases \(s\) by \(G\). Conversely shifting \(s\) by \(G\) shifts \(h_0\) by \(p(r-1)\), leaving \(e,F\) fixed. The residues from different choices are distinct, and every exceptional residue occurs since \(\gamma h_0>s\) forces \(F\ge1-e\) for \(e>0\). The count is \(\sum_{e=1}^{p-1}(e+1)=(r-2)/2\).

### Parameters at the two candidate caps

For the proof use the same definitions of \(u,e,v,F\) for a candidate \(h=h_0\) or \(h_0+1\), and put \(\Delta=h-(r-1)v=F-pe\). Since
\[
 F=(r-1)(\gamma h-s)-(p-1)e/p,
\]
we have \(F\ge2-p\) at \(h_0\). Increasing \(h\) by one raises \(F\) by at least \(p+1\), including when \(e=p-1\) rolls over to zero. Thus \(F\ge3\) at \(h_0+1\). As \(s\to\infty\) for fixed \(p\), \(\Delta,F\) remain bounded and
\[
 v/h\to b,\quad u/h\to a,\quad (u+v)/h\to z .
\]
In particular all the constructions below can take \(u>v>1\). For the explicit range, write \(v_0\) for the value at \(h_0\). The strict inequality \(h_0>s/\gamma\) implies \(h_0>(r-1)(v_0-1)\), since \(v_0=s-(\epsilon+1/p)h_0+e/p\). When \(v_0\ge4(p+1)^2\) this gives \(u\ge2v_0\), and passing to \(h_0+1\) reduces \(v\) by at most two. Equation (5) already excludes every cap below \(h_0\) at the densities in (A), and smaller densities cannot improve the defect.

### Construction when \(e=0\) or \(F\ge2\)

The construction uses a fixed number \(w\) of pending rows at each level, where \(w\) is a positive multiple of \(r\) bounded in terms of \(p\). Reserve the pairing counts if present.

* If \(\Delta\ge0\), use \(r\) rows in groups of \(p+1\) with uniform primary count \(u\). All \(w=r\) pending remainders are \(v\), so set \(D_0=0\). In this case \(\Delta+e>0\) since \(h>s/\gamma\). This includes \(e=0\).
* Otherwise \(d=-\Delta\) satisfies \(1\le d\le pe-2\). Start with \(r(r-d-1)\) rows. In each group of \(p+1\) use \(e\) primary counts of \(u+1\) and the others \(u\), at defect \(pu+e=h\). Among the residual counts \(v-1,v\), form \(r-pe\) groups of size \(r\), each with \(d+1\) smaller and \(r-d-1\) larger counts. All larger counts are used, and each such group has defect \((r-1)v-d=h\). Exactly \(w=r(pe-d-1)>0\) smaller counts remain pending. Set \(D_0=1\).

Given a level with \(w\) pending counts \(v-D_i\), take \(B\) copies and add \(w\) groups of \(p+1\) new rows. Let
\[
 D_{i+1}=\min\{v,e+(p-1)(\Delta+(r-2)D_i)\},\qquad
 t=\max\left\{0,\left\lceil\frac{D_{i+1}-e}{p-1}\right\rceil\right\}.
\]
Use one count \(u+D_{i+1}\) and \(p\) counts \(u-t\) per new group. The largest \(p\) sum to at most \(h\). Each new residual of size \(v+t\) joins \(r-1\) previous pending counts of size \(v-D_i\), at defect at most \(h\) since \(t\le\Delta+(r-2)D_i\). These groups use exactly the available \(Bw\) pending counts, leaving \(w\) new ones of size \(v-D_{i+1}\).

The first untruncated increment is at least one. In the second starting case this uses \(\Delta+r-2\ge r-pe\ge2p\). Subsequent untruncated increments multiply by \(L\), so the construction reaches \(D_j=v\) by the first level with \(S_j\ge v\). The row count \(M\) grows by the rule \(M\mapsto BM+w(p+1)\), hence \(M=O_p(s^\alpha)\). All row counts are multiples of \(r\). At the end every row has a primary slot, and exactly \(M-w\) rows have secondary slots, in groups of \(r\). Pairing when present therefore gives at most \(\kappa M-w/r\) colors. Since \(w/r\ge1\), the padding argument for (A) works whenever \(K\delta M\le1\), which follows for \(0<\delta\le c_p s^{-\alpha}\) with \(c_p\) sufficiently small.

### Obstruction when \(e>0\) and \(F\le1\)

Here \(1\le d=pe-F<r-1,\ h=(r-1)v-d\), using \(h>(r-1)(v-1)\). Set
\[
 J=u-v,\qquad C'=rv-pe,\qquad
 \lambda=\frac{u-pv+e}{J}=\frac{1+F/J}{p+1},\qquad
 g(x)=x-\lambda\min\{(x-v)_+,J\}.
\]
Since \(J\ge v\ge4(p+1)^2\) and \(2-p\le F\le1\), we have \(0<\lambda<1/p\) and \(g(u+v)=C'/p\). This increasing weight is subadditive for sums at most \(u+v\), by the capped-length proof in the main text.

Every column on \(n\ge p+1\) rows has total \(g\)-weight at most \(C'\). Indeed its integer minimum is at most \(u\). If the minimum is below \(v\), its mass is at most \(h+v-1=C'+F-1\le C'\). Otherwise write the minimum as \(v+t,\ 0\le t\le J\). We must deduct at least \(t+F\) from the mass bound \(h+v+t\). If \(F\le0\), the deduction is at least \((p+1)\lambda t=t+Ft/J\ge t+F\).

It remains to consider \(F=1\). Increase a largest entry until the sum outside a minimum is exactly \(h\). If some entry is at least \(u\), the deduction is at least \(\lambda J+p\lambda t\ge1+t\), with equality at \(t=J\) and \(p\lambda<1\). This covers \(n=p+1\) because the largest \(p\) entries sum to \(h\). If all are below \(u\), then \(p+2\le n\le r-1\). Put \(X=h-(n-1)v=(r-n)v-d\). Here \(t\le X/(n-1)\) and \(X\ge v-d\ge(p+1)^2\) by the size hypothesis. The exact deduction is \(\lambda(X+t)\ge(X+t)/(p+1)\ge1+t\), using \(X-pt\ge X/(p+1)\).

In the unpaired case every column of support at most \(p\) has weight at most \(p g(u+v)=C'\), and each row has weight at least \(C'/p\).

In the paired case write \(R=(u+v)/h\) and \(\widehat W(x)=g(hx)/C'\) for \(0\le x\le R\), so \(\widehat W(R)=1/p\). Its minimum slope is bounded below by
\[
 (1-\lambda)h/C' >
 \left(1-\frac{1+1/v}{p+1}\right)
 \left(1-\frac1r\right)\left(1-\frac1v\right).
\]
At \(v\ge4(p+1)^2\) this exceeds \(1/2\) for \(p=2\), and \(2/3\) for \(p\ge3\), as is seen at \((p,v)=(2,36),(3,64)\) and by monotonicity. For \(p=2\) extend constantly at \(1/2\). If one entry reaches the cap, the remaining mass is at least \(R\). Otherwise trim to total \(R\) and restore one unit of mass at the minimum slope.

For \(p\ge3\) use the extension in (6) of the main text with \(z\) replaced by \(R\) and \(A=1/p\), recomputing its slope and intercept by that formula. The only estimate to recheck is the mixed column bound. Indeed,
\[
 0<z-R\le\gamma/h<2/((r-1)(v-1)),\qquad R>1/p .
\]
For \(p=3\), the mixed bound is \(5/6+7/12-R\le1\) since \(R>14/33-2/(11\cdot63)>5/12\). For \(p\ge4\) it is equivalent to \(R\ge p/(p^2-2)\). This follows from
\[
 R>z-1/(4(r-1))=1/p+3/(4(r-1))>p/(p^2-2),
\]
where the last inequality is \(3p(p^2-2)>8(p^2+p-1)\) for \(p\ge4\). The extension is pointwise at most \(g(hx)/C'\), preserving the larger-support estimates. Thus in either paired case every row without a private color has weight at least \(\kappa\), and each nonprivate column has weight at most one. Private-color deletion forces \(k/m\ge\kappa\). This proves (D).

## Checks and scope

Run `python3 -B check_intervals.py` for a multiplicity check of the constructions by matching pieces of equal sizes as in (15), and numerical checks near the two critical support configurations. The checker verifies 477 rounded blocks for (A), 2,992 blocks for (D) including 312 with the extra unit, and four exact integer obstruction certificates. There are 945 numerical tests of the deviations. The limiting statements and (D) are analytic. The constants of (D) are not optimized, and (D) leaves open the full list of small-size corrections for general \(p\). The [main text](PROOF.md) contains the source links, prior results, and separate finite checks.
