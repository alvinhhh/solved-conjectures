# The first color saving in balanced complete multipartite graphs

Let \(m,k\ge2\) and \(s\ge1\) be integers. Let \(m\) independent parts each have \(s\ge1\) vertices, with all edges between distinct parts. Let \(D_k(m,s)\) be the smallest possible maximum same-color degree in an ordinary coloring with at most \(k\) colors. For \(k\ge m\) the defect is zero. The minimum color count \(\chi_h\) at an integer cap \(h\ge0\) may equal one. All-rebel utility equals \((m-1)s-2D_k(m,s)\).

For every \(m/2\le k<m\), the defect exceeds \(10s/17\) by order \(1+s((m-k)/m)^{\log_{10}4}\), with absolute constants. The precise statements are (8)–(10) and (13)–(14). The smallest defect permitting fewer colors than parts for some number of parts is just above \(10s/17\), with two arithmetic obstructions and a small exception. At this cap the least number of parts permitting even one saving is of order \(s^{\log_4 10}\). The proof first treats the continuous bound and the density \(41/42\), then gives bounds and constructions in every interval between consecutive reciprocal densities. All colorings in the conclusions are integral.

[The interval extension](INTERVALS.md) proves the corresponding sharp powers of the distance below every fixed density \(1/p\) and \(1/2+1/p\). For example, as \(s\to\infty\) and \(k/m\to5/6\) strictly from below, \(D_k/s\to33/47\). At \(k/m=5/6\) itself, the known value tends to \(2/3\). The extension gives a rounded integer threshold at each such boundary for sufficiently large parts. Equations (8) and (16) give all-size thresholds just below densities \(1\) and \(1/2\).

## A sharp family above five sixths

For \(5m/6\le k<m\), put \(B=k-5m/6\). Then
\[
\boxed{\displaystyle
 D_k(m,s)\ \ge\
 \left\lceil\frac{2(m-B)s}{3m-B}\right\rceil .} \tag{1}
\]
In particular every \(k<m\) requires defect strictly greater than \(10s/17\), by monotonicity and the bound proved below.

For integers \(r\ge7\) and \(m\) divisible by \(6\) and \(r\), set
\[
 k=\frac m2+\frac m3+\frac mr,\qquad
 H=\left\lceil\frac{2(r-1)s}{3r-1}\right\rceil.
\]
Then \(D_k(m,s)\in\{H,H+1\}\). Equality \(D_k=H\) holds whenever
\[
 (3H\ge 2s)\quad\text{or}\quad
 \left\lfloor\frac H{r-1}\right\rfloor\ge
 \left\lceil\frac{2s-3H}{2}\right\rceil.
 \tag{2}
\]
A further sufficient condition below settles additional cases. In particular, for **every** positive integer \(s\) and \(42\mid m\),
\[
\boxed{\displaystyle
 D_{41m/42}(m,s)=
 \left\lceil\frac{3s}{5}\right\rceil+
 {\bf1}_{s\equiv5\pmod {10}}.} \tag{3}
\]
The correction is essential. With \(m=42,k=41\), the optimal defects at \(s=5\) and \(s=10\) are \(4\) and \(6\), respectively.

### Proof of the lower bound

Represent the coloring by its nonnegative matrix of counts, indexed by parts and colors. Each row sums to \(s\). Call a color *private* if it appears in exactly one row. If a column has sum \(M\) and smallest positive entry \(u\), its largest defect is \(M-u\). The bound below allows real entries as well, which will permit a strict equality test.

First take a real cap \(h\) in \([10s/17,2s/3]\). Set
\[
 z=s-h,\qquad b=z-h/2,\qquad C=h+b,\qquad A=(2z+2b)/3=C/3+b.
\]
Here \(0\le b\le h/5\), \(A\le C/2\) with equality just at the lower endpoint, and \(z=h/2+b<h\). Define
\[
 f(x)=x-\tfrac13\min\{(x-b)_+,z-2b\},\qquad x\ge0.
\]
On \([0,z]\) its successive slopes are \(1,2/3,1\), with breaks at \(b,z-b\). It satisfies \(f(z)=A\), \(f(x)+f(z-x)=A\) for \(0\le x\le z\), and
\(f(x)+f(y)\ge f(x+y)\) if \(x+y\le z\). Indeed, when both exceed \(b\) their combined deducted length is at most \(x+y-2b\), which is bounded by both \(x+y-b\) and \(z-2b\). When at most one exceeds \(b\), monotonicity of the deducted length suffices.

Use the weight \(F=f\) on \([0,z]\) and interpolate linearly from \(F(z)=A\) to \(F(h)=C/2\). Its last slope
\[
 L=\frac{C/2-A}{h-z}=\frac{h-5b}{6(h-z)}
\]
lies in \([0,1/3]\). In particular \(F\le f\) on \([0,h]\), and \(F(x)\le A+L(x-z)\) there.

**Column bound.** Every column meeting at least two parts has all entries at most \(h\). If it meets two, its weight is at most \(C\). If it meets \(n\ge3\), the minimum \(u\) is at most \(h/(n-1)\le h/2=z-b\). For \(u\le b\) use \(M\le h+u\le C\). For \(u>b\) each positive entry has a deduction of at least \((u-b)/3\). Thus
\[
 \sum F(x)\le h+u-n(u-b)/3\le C.
\]

**Row bound.** A row without private colors has weight at least \(A+C/2\). Entries at most \(z\) summing to \(y\ge z\) have total weight at least \(A+2(y-z)/3\). Trim to total \(z\), use subadditivity and restore the trimmed mass at slope at least \(2/3\). If all entries are at most \(z\), this yields at least \(A+2h/3>A+C/2\). If exactly one exceeds \(z\), its size \(x\le h\) leaves at least \(z\), and \(F(x)=C/2-L(h-x)\) gives the result. If \(j\ge2\) entries exceed \(z\), their weights and the lower bound \(F(x)\ge Lx\) for the others give
\[
 \sum F(x)\ \ge\ Ls+j(A-Lz)\ \ge\ Ls+2(A-Lz)=A+C/2.
\]

Delete the \(p\) colors meeting just one part and the rows they touch. At least \(m-p\) rows remain, and their column weights can only decrease. Thus
\((m-p)(A+C/2)\le(k-p)C\), and \(A+C/2\le C\) implies
\[
 \frac{k}{m}\ge \frac56+\frac bC=\frac56+\frac{2s-3h}{2s-h}.
 \tag{4}
\]
At \(h=10s/17\) the right side is one, excluding every smaller cap as well for \(k<m\). Rearranging (4) proves (1), since a cap above \(2s/3\) already gives that bound.

### Equality and rounding

Suppose \(0<b<h/5\) and (4) holds with equality. No private or unused color is possible. All row and column bounds are equalities. A column with two entries must have both equal to \(h\), since \(L>0\). For a column with at least three entries, if \(u\le b\), equality requires \(u=b\), \(M=C\) and no deduction, hence every entry equals \(b\). If \(u>b\), equality requires \(n=3\), \(M=h+u\), and each deduction exactly \((u-b)/3\). If \(u<h/2\) all entries would have to equal \(u\), forcing \(2u=h\). Thus \(u=h/2\), and all three entries equal \(h/2\). No row can consist solely of entries at most \(z\). As the only larger size is \(h\), each row contains one \(h\), leaving \(z=h/2+b\). Two copies of \(h/2\) do not fit, and filling this remainder entirely with copies of \(b\) would give weight \(z>A\). So each row has exactly one entry of each size \(h,h/2,b\).

For the construction choose any partition of the \(m\) rows into pairs, another into triples and another into groups of \(r\), using a fresh color for each group in each partition. With cap \(h=H\), put \(h\) vertices per row on its pair color. Put \(s-h-c\) on its triple color and \(c\) on its group of \(r\), where \(c=\max(0,\lceil(2s-3h)/2\rceil)\). The defects are bounded by \(h,2(s-h-c),(r-1)c\), proving (2). If (2) fails, \(2s-3H\) must be positive and odd, since \(H/(r-1)\ge(2s-3H)/2\). Raising the cap by one makes the rounded remainder at most \(\lfloor H/(r-1)\rfloor\), so the construction then works.

There is also a mixed construction when \(2s-3H=2c+1>0\). Write \(H=2a+1\). In every triple take triple entries \(a+1,a,a\), leaving group entries \(c,c+1,c+1\). Partition the rows into groups of \(r\) so that each gets at most \(\lceil2r/3\rceil\) larger group entries, by distributing those entries as evenly as possible and filling the other places. The triple defects are at most \(2a+1\). The group defects are at most \((r-1)c+\lceil2r/3\rceil\), so this suffices whenever that quantity is at most \(H\). A zero entry uses no vertex and imposes no constraint.

For \(r=7\) write \(s=10d+j\), \(0\le j<10\). The lower bound is \(H=6d+\lceil3j/5\rceil\). Test (2) holds for every residue except \(5,8\). At \(j=8\) the mixed construction applies with \(a=3d+2,\ c=d\). At \(j=5\), \(H=6d+3\) is exactly the continuous equality value. The necessary entry \(H/2\) is nonintegral, so the cap must increase by one. This proves (3).


## Bounds for every interval between consecutive reciprocal densities

The following common form applies with or without an initial pairing. Write \(\epsilon=0\) or \(1\), and choose an integer \(p\ge2\) so that
\[
 \frac{1}{p+1}\le \frac km-\frac{\epsilon}{2}<\frac1p.
\]
Thus \(\epsilon=0\) describes \(0<k/m<1/2\), and \(\epsilon=1\) describes \(1/2<k/m<1\). Define
\[
 \theta=\frac km-\frac{\epsilon}{2}-\frac1{p+1},
 \qquad b=\frac{\theta}{1-\theta}.
\]
Then
\[
 \boxed{\displaystyle D_k(m,s)\ \ge\
 \left\lceil\frac{s}{\epsilon+1/p+b}\right\rceil.} \tag{5}
\]
At \(k=m/2\), the defect is \(s\), as in the known divisible case. The case \((\epsilon,p)=(1,2)\) of (5) is (1). The strict upper endpoint in the definition of \(p\) matters. A change of \(p\) at such an endpoint can give a jump in the bound.

### Column weights without the initial pairing

Normalize the defect cap to one. Put \(z=1/p+b\), \(A=1/(p+1)+b/(1+b)\) and allow
\(0\le b\le 1/(p^2+p-1)\), so \(A\le1/p\). Set
\[
 g(x)=\frac{1}{1+b}\left(x-\frac{1}{p+1}
 \min\{(x-b)_+,1/p-b\}\right),\qquad x\ge0.
\]
One has \(g(z)=A\). The same capped-length argument used for \(f\) proves subadditivity on \([0,z]\) for sums at most \(z\). The smallest slope is \(\nu=p/((p+1)(1+b))\).

If a column has \(n\ge p+1\) entries and least entry \(u\), then \(u\le1/(n-1)\le1/p\). Its weight under \(g\) is at most
\[
 \frac{1+u-\frac n{p+1}(u-b)_+}{1+b}\le1.
\]
For rows of size \(z\), every column with at most \(p\) entries has weight at most \(pA\le1\). Every row has weight at least \(A\), proving \(k/m\ge A\) when \(\epsilon=0\).

### Adding the pairing term without assuming pairs in a coloring

Take \(p\ge3\) and rows of size \(1+z\). Define
\[
 (\mu,d)=
 \begin{cases}
 \big(2/3,\,[\,2(1+z)/3-1/2-A\,]/2\big)&p=3,\\
 \big((1/2+A)/(1+z),\,0\big)&p\ge4.
 \end{cases}
\]
These choices satisfy \(d\ge0\), \(\mu\le2/3\), \(\mu\le\nu\), and \(\mu(1+z)-2d=1/2+A\). Indeed \(p=3\) gives \(z\ge1/3,\ A\le1/3,\ \nu\ge11/16\). For \(p\ge4\), \(\mu\le(p+2)/(2p+2)\le3/5\) and \(\nu\ge19/25\). Also \(\mu z\le A\) since \(g(0)=0\) and its slopes are at least \(\mu\).

For \(0\le x\le1\), use
\[
 G(x)=
 \begin{cases}
 g(x)&x\le z,\\
 \min\{1/2,\max\{A,\mu x-d\}\}&x>z.
 \end{cases}
\]
Then \(G\le g\). Each nonprivate column contains only entries in this domain.

**Rows.** In any row without a private color the weight is at least \(1/2+A\). If one entry reaches the cap \(1/2\), the other entries sum to at least \(z\), giving at least \(A\) by monotonicity and subadditivity on \([0,z]\). Without a capped entry, every entry at most \(z\) has weight at least \(\mu x\), and each larger one has weight at least \(\mu x-d\). This suffices for \(d=0\), or if at most two entries exceed \(z\). Otherwise \(p=3\) and three such entries give at least \(3A\ge1/2+A\).

**Columns.** For \(n\ge p+1\) use \(G\le g\). For \(n=2\) use \(G\le1/2\). Consider \(3\le n\le p\). If every entry has weight at most \(A\), their sum is at most \(pA\le1\). If all have weight greater than \(A\), their weight is at most \(\mu n/(n-1)\le1\). Otherwise remove one smallest entry, of weight at most \(A\). The remaining entries sum to at most one. Each of weight at most \(A\) has \(G(x)-\mu x\le A-\mu z\) by the slope condition and the plateau. Each of larger weight has \(G(x)-\mu x\le-d\). At least one is larger, so the total is at most
\[
 A+\mu+(n-2)(A-\mu z)-d
 \ \le\ (p-1)A+\mu(1-(p-2)z)-d. \tag{6}
\]
For \(p=3\) the right side is \(5A/2+7/12-z\), increasing in \(b\) and at most \(131/132\) at \(b=1/11\). For \(p\ge4\) the desired upper bound of one is equivalent to
\[
 (1+pz)/2-(p+z)A\ge0.
\]
The left side has derivative \(p/2-A-(p+z)/(1+b)^2<0\), since \(b\le1/19\). At \(b=1/(p^2+p-1)\) it equals
\((p^3-2p^2-4p+2)/(2p^2(p^2+p-1))>0\). This proves the column bound in all cases.

Delete private colors and their rows as before, using \(1/2+A\le1\). The resulting necessary condition is \(k/m\ge 1/2+A\).

To deduce (5) in either case, suppose a smaller defect than the unrounded right side were possible. Increase \(b\) slightly, staying below \(1/(p^2+p-1)\), until the corresponding cap \(s/(\epsilon+1/p+b)\) is still above that defect. Divide every entry by this cap. The necessary condition just proved would require \(k/m\) at least the strictly increased \(\epsilon/2+A\), a contradiction. Integer rounding gives (5).

### Exact and near-exact families

For any \(p\ge2\) and integer \(r>p(p+1)\), suppose \(p+1\) and \(r\) divide \(m\), and \(m\) is even when \(\epsilon=1\). Put
\[
 k=\frac{\epsilon m}{2}+\frac m{p+1}+\frac mr,
 \qquad H=\left\lceil\frac{s}{\epsilon+1/p+1/(r-1)}\right\rceil .
\]
The coloring that partitions the rows independently into groups of sizes \(2\) (when \(\epsilon=1\)), \(p+1\), and \(r\) proves
\[
 D_k=H\quad\text{if}\quad
 \epsilon H+\lfloor H/p\rfloor+\lfloor H/(r-1)\rfloor\ \ge\ s. \tag{7}
\]
Give the rows equal counts on the respective group colors, up to the displayed capacities, totaling \(s\). Any group color then has defect at most \(H\), and (5) supplies the reverse inequality. In particular the unrounded lower bound is attained whenever its value is an integer divisible by both \(p\) and \(r-1\). For \(\epsilon=1\), even when (7) fails the indicated sum is at least \(s-1\), since the sum of the two rounding losses is strictly less than two. Hence \(D_k\le H+1\).

For \(\epsilon=0\) the same argument gives \(D_k\le H+p-1\). Failure of (7) forces \(p\nmid H\), since losing less than one in a single floor cannot cause failure. Raising the cap to the next multiple of \(p\) increases the capacity by at least one.

A further rounding test works for either value of \(\epsilon\). Write \(H=pa+e\) with \(0\le e<p\), and \(c=s-\epsilon H-a-1\). If \(c\ge0\), give \(e\) members of each group of \(p+1\) the count \(a+1\) and the others \(a\). The defects are at most \(pa+e\), and the residuals are \(c,c+1\) with proportion \((p+1-e)/(p+1)\) of the latter. Balancing these larger residuals across the groups of \(r\) proves that \(D_k=H\) whenever
\[
 (r-1)c+\left\lceil\frac{r(p+1-e)}{p+1}\right\rceil\le H.
\]
If \(c=0\), every positive residual is one, so the left side may be decreased by one.

### Rigidity when the real bound is met

Suppose \(0<\theta<1/(p(p+1))\) and equality holds in the **unrounded** (5). Then \(r=1/\theta\) is an integer, and every row has exactly the entries
\[
 h\quad(\epsilon=1),\qquad h/p,\qquad h/(r-1),
 \qquad h=D_k(m,s).
\]
These belong to columns supported on \(2\) (when present), \(p+1\), and \(r\) rows, respectively. In particular each indicated group size divides \(m\), and both \(p\) and \(r-1\) divide \(h\). The converse follows from the group construction. Thus for \(\epsilon=1\) and the divisibilities of \(m\) above, if the unrounded expression for \(H\) is an integer, the defect is that integer plus one precisely when one of these two required divisibilities of \(H\) fails.

For \(\epsilon=1,p=2\) this was proved after (4). In all other cases normalize to cap one as in (5). Equality requires every column and row inequality to be tight, with neither unused nor private colors. In the unpaired case a column on at most \(p\) rows has weight at most \(pA<1\). In the paired case supports \(3\) through \(p\) are excluded by the strict bound in (6) and its two simpler cases. In the all-large case with \(p=3\), use \(d>0\) for strictness. Each support \(n\ge p+1\) must either attain mass \(1+b\) without deduction and have all entries \(b\), or have \(n=p+1\) and minimum entry \(u>b\). In the latter case each deduction in the numerator of \(g\) is exactly \((u-b)/(p+1)\). If \(u<1/p\), this forces all entries equal to \(u\), contradicting tightness of the cap. Hence every entry is \(1/p\).

When pairing is present, a row without a pair would now have weight at least \(\nu(1+z)>1/2+A\) by the bounds above. A row cannot contain two pair entries of weight \(1/2\). Its one pair entry must equal one, since otherwise the remaining entries are all at most \(z\) and sum to more than \(z\), giving strictly more than \(A\) by the positive minimum slope on that interval. Whether paired or not, the remaining mass \(z=1/p+b\) cannot contain two entries \(1/p\), and using only entries \(b\) would give weight \(z/(1+b)>A\). Hence the row has one of each. The column of entries \(b\) has support \((1+b)/b=1/\theta\), as asserted.

## The sharp threshold for saving a color

For \(s\ge1\) put
\[
 h_0=\left\lfloor\frac{10s}{17}\right\rfloor+1,\qquad
 h_*(s)=h_0+
 {\bf1}_{\,s\equiv5\pmod{17}\ {\rm or}\ (s\equiv15\pmod{17},\ s>15)}.
 \tag{8}
\]
For **all** \(m\) and \(k<m\), \(D_k(m,s)\ge h_*(s)\). For **each** \(s\) there is an explicit \(M(s)\) such that
\[
 \boxed{\displaystyle
 D_k(m,s)=h_*(s)\qquad
 (m\ge M(s),\quad m-\lfloor m/M(s)\rfloor\le k<m).} \tag{9}
\]
In particular this determines the eventual defect for \(k=m-j\) for every fixed positive \(j\), including the integral corrections. Equivalently, it characterizes exactly when an integer cap permits a coloring with fewer colors than parts for *some* number of equal parts. The sharp infimum of \(D_k(m,s)/s\) over \(k<m\) and positive \(m,s\) is \(10/17\), never attained.

### Two arithmetic obstructions

Equation (4) already proves \(D_k\ge h_0\). For the two additional obstructions suppose \(h=h_0=2a+1\) and put \(v=s-h-a\). In the two residue classes the parameters are as follows.

| Part size | \(h\) | \(v\) | Relation |
|---|---|---|---|
| \(17t+5,\ t\ge0\) | \(10t+3\) | \(2t+1\) | \(h=5v-2\) |
| \(17t+15,\ t\ge1\) | \(10t+9\) | \(2t+2\) | \(h=5v-1,\ v\ge4\) |

Write \(C=6v-2,\ x_0=a+v=s-h,\ J=a-v\), and set
\[
 \lambda=
 \begin{cases}
  1/3 & h=5v-2,\\
  v/(3v-2) & h=5v-1.
 \end{cases}
 \qquad
 f(x)=x-\lambda\min\{(x-v)_+,J\},\qquad
 W(x)=\min\{C/2,f(x)\}.
\]
In both cases \(J\ge0,\ f(x_0)=C/2\), and the same capped-length argument proves that \(f\) is subadditive for sums at most \(x_0\). In any row free of private colors all entries are at most \(h\). If one reaches the weight cap, the others sum to at least \(x_0\), so their total weight is at least \(C/2\). Otherwise trim to total \(x_0\) and restore the remainder at slope at least \(1-\lambda\), giving at least \(C/2+(1-\lambda)h\ge C\). For the last inequality, in the first case use \(2(5v-2)/3\ge3v-1\), and in the second use \(\lambda\le2/5\).

Every column of support two has weight at most \(C\). For support \(n\ge3\), the minimum entry \(u\) is an integer at most \(a\). When \(h=5v-2\), \(C=h+v\), so the bound follows from the mass inequality and the deduction of at least \((u-v)_+/3\) for each entry.

Now let \(h=5v-1,\ v\ge4\). Here \(C=h+v-1\), so \(u\le v-1\) suffices. Otherwise write \(u=v+t\), with \(0\le t\le J\). The support satisfies \(3\le n\le5\). For an upper bound increase a largest entry until the sum outside one smallest entry is exactly \(h\). The total is now \(C+1+t\), so it suffices to deduct \(1+t\) using \(f\). If the largest entry is at least \(a\), the total deduction is at least
\[
 \lambda J+2\lambda t=v/2+2\lambda t\ge 1+t.
\]
Indeed \(2\lambda<1\) and equality holds at \(t=J=(3v-2)/2\). This also settles every three-entry column, since its two largest entries now sum to \(2a+1\).

If every entry is below \(a\), \(n=4\) or \(5\) and the exact deduction is \(\lambda((6-n)v-1+t)\). The required inequality simplifies to
\[
 (6-n)v^2-4v+2\ \ge\ (2v-2)t.
\]
For \(n=4\), \(t\le(2v-1)/3\le v-1\) suffices. For \(n=5\), \(t\le\lfloor(v-1)/4\rfloor\). If \(v=4\) this gives \(t=0\), and for even \(v\ge6\) use \(v^2-4v+2\ge(v-1)^2/2\). Thus all column weights are at most \(C\). Deleting private colors and their rows now forces \(k\ge m\). This proves the obstruction in (8).

### A finite construction at every other cap in (8)

Take \(h=h_*(s)\) and temporarily exclude \(s=15\). Set
\[
 e=h\bmod2,\qquad a=\lfloor h/2\rfloor,\qquad v=s-h-a,\qquad \Delta=h-5v.
\]
For \(v\le0\), take \(M(s)=6\), with one color on \(h\) vertices per row of each pair, and one on \(s-h\le a\) vertices per row of each triple, using at most five colors in total. Here and below \(h\le s\).

For \(v>0\) we have \(\Delta\ge0\) and \(\Delta+e>0\). Indeed
\[
 2\Delta=17h-10s-5e.
\]
At \(h_0\) we have \(17h_0-10s=17-(10s\bmod 17)\in\{1,\ldots,17\}\), of the same parity as \(h_0\). For odd \(h_0\) the only negative \(\Delta\) cases correspond to differences one and three, just the two residue classes in the table and \(s=15\). After the indicated increase by one, \(h\) is even and \(\Delta>0\).

Define \(D_0=0,\ N_0=1\) and iterate
\[
 D_{i+1}=\min\{v,\Delta+e+4D_i\},\qquad N_{i+1}=10N_i+3.
\]
Let \(j\) be the first index with \(D_j=v\). It is finite since before truncation \(D_i=(\Delta+e)(4^i-1)/3\). We may take
\[
 M(s)=6N_j=8\cdot10^j-2 .
\]
The following construction explains the factor ten. Reserve \(h\) vertices of each row for a pair color. The remaining \(a+v\) vertices of each row are divided between a triple color and a color on six rows, allowing zero counts. In a block of \(N_i\) rows all counts are assigned except for \(v-D_i\) vertices of one specified row. The initial rows reserve \(a\) vertices each for triple colors to be grouped at the end, leaving \(v\) unassigned in a one-row block.

To build the next block take ten disjoint blocks of level \(i\) and three new rows. Give the new triple a fresh color on
\[
 a+e+t,\quad a-t,\quad a-t,
 \qquad t=D_{i+1}-e=\min\{v-e,\Delta+4D_i\}.
\]
The counts are nonnegative because \(0\le t\le v\le h/5\le a\). The largest two sum to \(h\). The remaining counts on this triple are \(v-D_{i+1},v+t,v+t\). For each of the latter two rows take a fresh color joining those \(v+t\) vertices to the unassigned counts from five different earlier blocks. The largest defect of that color is at most
\[
 v+t+4(v-D_i)\le h.
\]
There is one unassigned count \(v-D_{i+1}\) left, as desired.

Take six disjoint copies at the last level. Group all rows into pairs and the \(6\cdot10^j\) initial rows into triples, using fresh colors for all groups. Each row now has its pair and triple counts. The six final unassigned counts are zero, so only \((M(s)-6)/6\) six-row colors were needed. The total number of colors is at most
\[
 \frac{M(s)}2+\frac{M(s)}3+\frac{M(s)-6}6=M(s)-1 .
\]
This construction uses only integers, even at a cap one unit above a strict lower bound.

### The exception \(s=15\)

Here \(h_0=9\) is attainable. In 130 rows use one fresh color per pair on nine vertices of each row. For the remaining six vertices use the following counts.

* Forty triples each have a fresh color with counts \(5,4,4\). This leaves 40 singletons and 80 counts of size two.
* The remaining ten rows split as \(3+3\). For each of these twenty counts of size three, take four counts of size two from different rows and give the five counts a fresh color. The largest defect is \(11-2=9\).
* Group the 40 singletons ten to a color.

This uses \(65+40+20+4=129\) colors, so \(M(15)=130\) works.

The number 130 is best possible. Give entries of sizes 1 through 9 the respective integer weights
\[
 (26,49,64,79,102,128,128,130,130).
\]
The minimum weight of a partition of each integer from 1 to 15 using these pieces is
\[
 (26,49,64,79,102,128,128,130,130,156,179,194,209,232,258).
\]
These values follow successively from \(L(0)=0\) and \(L(j)=\min_{1\le i\le\min(j,9)}(w_i+L(j-i))\). The maximum weight of a nonprivate column for each possible minimum entry \(u=1,\ldots,9\) is
\[
 (260,260,256,260,232,258,258,260,260).
\]
To check this list, remove one minimum entry and maximize the remaining weight among partitions of a total at most nine into pieces at least \(u\). Thus deletion of private colors gives \(k/m\ge258/260\). Using complete 130-row blocks and private remainders proves the exact chromatic threshold
\[
 \chi_9(m,15)=\left\lceil129m/130\right\rceil.
\]
Six-row blocks of pairs and triples with counts ten and five give defect ten at \(k\ge\lceil5m/6\rceil\). Consequently for \(5m/6\le k<m\), \(D_k(m,15)\) is nine if \(130k\ge129m\) and ten otherwise.

For any \(s\), use disjoint palettes on \(\lfloor m/M(s)\rfloor\) complete blocks and use one private color per remaining row. This proves (9). Finally \(h_*(s)\le10s/17+2\) and \(D_k>10s/17\) for all \(k<m\), proving the infimum claim.


## How many parts are necessary?

The power of \(s\) in the construction for (9) is optimal. In fact, write \(m_{\min}(s,h)\) for the least number of parts admitting at most \(m-1\) colors at cap \(h\), and
\[
 \sigma(s,h)=\sup_m\frac{m-\chi_h(m,s)}{m},
 \qquad
 \alpha=\log_4 10 ,
\]
where \(\chi_h\) is the minimum number of colors for that cap. For integers \(h\ge h_*(s)\) with
\(0<\eta=17/10-s/h\le10^{-6}\),
\[
 \boxed{\displaystyle
 m_{\min}(s,h)=\Theta(\eta^{-\alpha}),\qquad
 \sigma(s,h)=\Theta(\eta^\alpha).} \tag{10}
\]
All constants are absolute. In particular at the smallest possible cap \(h=h_*(s)\), the first saving requires \(\Theta(s^{\log_4 10})\) parts as \(s\) tends to infinity. For a saving of \(j\ge1\) colors at this cap, the minimum number of parts is \(\Theta(j s^{\log_4 10})\), uniformly in \(j\).

For the construction above one has \(v\le h/5\) and
\(\Delta+e=5\eta h-3e/2\ge2\eta h\). Indeed \(17h-10s\) is positive, and for odd \(h\) it is at least five by the two obstructions, since the exceptional small case is outside this range of \(\eta\). The construction applies also at larger caps satisfying these conditions. Hence
\[
 j=\left\lceil\log_4(1+3v/(\Delta+e))\right\rceil,\qquad
 M=8\cdot10^j-2\le80(1+3/(10\eta))^\alpha.
\]
Here \(j\) denotes the level of the construction. One saving on \(M\) rows gives the upper bound for \(m_{\min}\) and the lower bound for \(\sigma\). For the other directions it suffices to show that **every** coloring at this cap satisfies
\[
 (1-k/m)_+=O(\eta^\alpha). \tag{11}
\]
An integer saving then requires \(m=\Omega(\eta^{-\alpha})\). Repeating blocks or applying (11) to \(j\) savings yields the last assertion, since \(17h_*(s)-10s\) is bounded above and below by positive constants and \(h_*(s)=\Theta(s)\).

### A weight near the critical density

Normalize the cap to one, so rows have sum \(1+R\) where \(R=7/10-\eta\). We give details of the weight, since linear bounds in \(\eta\) alone would give a different power of \(s\). Put
\[
 q=1/5,\qquad \tau=10^{-4},\qquad d=2\eta/3,\qquad
 P(x)=\int_0^x \min\{1,(t/\tau)^{\alpha-1}\}\,dt,\qquad
 Q(x)=P(x+d)-P(d)\quad(x\ge0).
\]
Both functions are increasing and convex, vanish at zero and lie between \(x-\tau\) and \(x\). We will use
\[
 P(4x)\le10P(x),\qquad xQ'(x)\le\alpha Q(x).
\]
The first follows by scaling the integral and \(4^\alpha=10\). For the second, \(Q'(t)\ge(t/x)^{\alpha-1}Q'(x)\) for \(0\le t\le x\), by the same comparison of the integrands. Integrate to obtain the claim.

Define
\[
 A(t)=\max\{Q(t),\,9t/8-q/8\}\quad(0\le t\le q),\qquad
 b_0=1/100,\qquad b_1=R/2-q.
\]
For \(0\le t\le b_0\) let \(B(t)=\min\{5Q(t/4),3t/5\}\). Extend \(B\) by linear interpolation from \((b_0,3b_0/5)\) to \((b_1,1/10)\). At \(b_0\), \(5Q(b_0/4)\ge5b_0/4-5\tau>3b_0/5\), so the pieces agree. Use the following weight on \([0,1]\).
\[
 W(x)=
 \begin{cases}
 q-A(q-x)&0\le x\le q,\\
 q+B(x-q)&q\le x\le R/2,\\
 3/5-W(R-x)&R/2\le x\le R,\\
 3/5&R\le x\le1 .
 \end{cases} \tag{12}
\]
It is continuous, nondecreasing, and \(W(0)=0\). The powers encode two exact constraints. In a column of six entries one positive deviation above \(q\) can be balanced by four negative deviations in the defect sum, with the fifth negative deviation omitted. A column of three entries can balance one increase above \(1/2\) by two decreases. These factors give the relation \(4^\alpha=5\cdot2\).

We record three elementary estimates.

1. For \(0\le x\le q\), \(W\) is concave and \(x\le W(x)\le\min\{x+\tau,9x/8\}\), from the definition of \(A\). Also \(A(t)=Q(t)\) for \(t\le q-8\tau\).
2. On \([1/10,\,2R/3]\), \(W\) is 1-Lipschitz. For \(1/10\le x\le q\) this follows from \(A(q-x)=Q(q-x)\). On the first piece of \(B\), wherever the \(5Q(t/4)\) branch is used, its slope is bounded by \(\alpha\,5Q(t/4)/t\le3\alpha/5<1\), as \(4^5>10^3\). The linear pieces have slopes below one, and reflection only uses arguments at least \(R/3>1/10\) on the indicated interval.
3. Compare with
\[
 \phi(x)=
 \begin{cases}
 x&0\le x\le1/5,\\
 (2x+1/5)/3&1/5\le x\le1/2,\\
 x-1/10&1/2\le x\le7/10,\\
 3/5&7/10\le x\le1 .
 \end{cases}
\]
Then \(|W(x)-\phi(x)|\le1/1000\). In fact \(|B(t)-2t/3|\le1/1500\) on the first piece, since \(5Q(t/4)\ge5t/4-5\tau\), and the other branch differs by \(t/15\). On the linear extension check both endpoints, where the signed differences are \(-1/1500\) and \(\eta/3\). For the reflected piece use \(\phi(x)+\phi(7/10-x)=3/5\) on \([0,7/10]\) and the 1-Lipschitz property of \(\phi\), losing at most another \(\eta\). The end pieces follow directly. Also \(W(x)\le x\) for \(x\ge q\) by the slope bound from \(q\) to \(2R/3\), and then the comparison with \(\phi\), for which \(x-\phi(x)>1/1000\) there.

### Row and column estimates

To see that \(W\) is subadditive for sums at most \(R\), by reflection it suffices to show that three nonnegative terms \(x\le y\le z\) summing to \(R\) have total weight at least \(3/5\). If \(x+y\le q\), concavity on \([0,q]\) and \(W(0)=0\) give the claim. Otherwise \(y>1/10\) and \(x+y\le2R/3\). For \(x\le q\) use \(W(y+x)-W(y)\le x\le W(x)\). For \(x>q\) all three weights are at least \(q\).

Every row free of private colors therefore has weight at least \(6/5\). Indeed an entry at least \(R\) leaves mass at least \(R\), giving \(3/5\) twice. If all entries are smaller, \(W(x)\ge3x/4\) up to \(R\), since \(W(x)\ge x\) up to \(q\) and \(\phi(x)\ge4x/5\) on \([q,R]\). Now \(3(1+R)/4>6/5\).

Every nonprivate column has weight at most
\[
 6/5+E,\qquad E=10P(13\eta)=O(\eta^\alpha).
\]
Write \(n\) for the number of positive entries and \(u\) for their minimum.

* **Two entries.** Use \(W\le3/5\).
* **Four or five.** If an entry exceeds \(1/2\), its deduction \(x-\phi(x)\) is at least \(1/10\), and each other deduction is at least \((u-q)_+/3\) since each other entry is at most \(1/2\). Thus the total \(\phi\)-weight is at most \(1+u-1/10-(n-1)(u-q)_+/3\le11/10\). Otherwise the linear upper bound \(\phi(x)\le(2x+1/5)/3\) gives total at most \((2n/(n-1)+n/5)/3\le7/6\). The comparison error of at most \(5/1000\) suffices.
* **At least seven.** For \(u\le1/100\) use \(W(x)\le9x/8\), giving total at most \(9(1+u)/8<6/5\). Otherwise \(n\le101\) and \(W(x)\le x+\tau\), giving at most \(7/6+101\tau<6/5\).
* **Six.** For \(t\ge0\) with \(q+t\le1\) we have \(W(q+t)-q\le5Q(t/4)\). This is the definition up to \(b_0\), and afterwards follows from \(5Q(t/4)\ge5t/4-5\tau\ge t\). If all entries are at most \(q\), we are done. Otherwise let \(T\) be the sum of the positive deviations above \(q\). List the negative deviations in absolute value and pad with zeros to five numbers \(d_i\). Their four smallest sum to at least \(T\), because the defect omits the smallest entry. Their mean is at least \(T/4\). By convexity,
\[
 \sum_i A(d_i)\ge\sum_iQ(d_i)\ge5Q(T/4).
\]
This pays for all positive deviations by the bound just proved and superadditivity of the convex function \(Q\) with \(Q(0)=0\).
* **Three.** At most one entry can exceed \(1/2\). If the largest is at most \(1/2+\eta\), each weight is at most \(2/5+Q(2\eta)\), enough by the definition of \(E\). If the largest is \(1/2+t\) with \(t\ge1/2-R/2\), the others are at most \(R/2\), so the total is at most \(3/5+2(3/10)\). In the remaining range \(\eta<t<1/2-R/2\), the two smaller entries are at most \(1/2-t\). Reflection bounds the total by
\[
 6/5+Q(t+\eta)-2B(t-\eta).
\]
Here \(A(t+\eta)=Q(t+\eta)\) since \(t+\eta<q-8\tau\). When \(t<11\eta\) the excess is at most \(P(13\eta)\). For \(t\ge11\eta\), if \(B(t-\eta)\ge3(t-\eta)/5\), use \(t+\eta\le6(t-\eta)/5\). Otherwise \(B(t-\eta)=5Q((t-\eta)/4)\). The choice of shift gives \(t+\eta+d=4((t-\eta)/4+d)\), so
\[
 Q(t+\eta)-10Q((t-\eta)/4)\le9P(d)\le E.
\]

Private-color deletion now yields \(k/m\ge(6/5)/(6/5+E)\), proving (11) and (10).

### The order of the defect throughout the half-to-full range

Write \(\beta=1/\alpha=\log_{10}4\) and \(\delta=(m-k)/m\). Uniformly over all integers \(s\ge1,\ m/2\le k<m\),
\[
 \boxed{\displaystyle
 D_k(m,s)=\frac{10s}{17}+
 \Theta\!\left(1+s\delta^{\,\log_{10}4}\right).} \tag{13}
\]
The constants are absolute. In particular the power of the missing color fraction in the limit \(k/m\to1\) is sharp when the power term exceeds the integer rounding scale.

For the lower bound put \(D=D_k\), \(\eta=17/10-s/D>0\). Inequality (11) implies \(\eta=\Omega(\delta^\beta)\) for \(\eta\le10^{-6}\). For larger \(\eta\) this still holds since \(\delta\le1\). Thus \(D-10s/17=10D\eta/17=\Omega(s\delta^\beta)\). The strictly positive difference is also at least \(1/17\) by integrality.

Here is a finite rounded upper bound. For any \(j\ge0\) write \(N=4^j,\ M=8\cdot10^j-2\). If \(\delta M\le1\), an integer \(1\le h\le s\) suffices whenever
\[
 (17N-8)h\ \ge\ (10N-4)s+3N(h\bmod2). \tag{14}
\]
Indeed, in the notation of the construction for (9), when \(v>0\) this is exactly \((\Delta+e)(4^j-1)\ge3v\). It forces \(\Delta+e>0\) and hence \(\Delta\ge0\), so the construction terminates by level \(j\). The case \(v\le0\) needs only six rows. The resulting block has at most \(M\) rows per saving, and \(m-k\) disjoint blocks fit by the hypothesis.

When \(\delta\le1/6\), take the largest such \(j\). Rounding \((10N-4)s/(17N-8)\) up to an even integer costs less than two. If that exceeds \(s\), use the ordinary bound \(D_k\le s\) by grouping rows in pairs and perhaps one singleton. Thus
\[
 D_k-\frac{10s}{17}
 < 2+\frac{12s}{17(17N-8)}
 \le 2+\frac{4s}{51}4^{-j}
 <2+2s\delta^\beta .
\]
The last inequality uses \(4^{-j}<(80\delta)^\beta\) by maximality and \(\beta<2/3\). For \(\delta>1/6\) the same final bound follows from \(D_k\le s\). This proves (13).

## Exact finite formulation and a second sharp threshold

There is an exact integer formulation in terms of multiplicities of pieces. It also explains why weight certificates can give the sharp *limiting* color density for any fixed \(s,h\).

Identify a multiset of entries in \(\{1,\ldots,s\}\) with its vector of multiplicities. Let \(\mathcal R\) consist of all partitions of \(s\), and \(\mathcal C\) of all nonempty multisets for which the sum minus one smallest entry is at most \(h\). Then
\[
 \chi_h(m,s)=
 \min\left\{\sum_{C\in\mathcal C}y_C:
 \sum_{R\in\mathcal R}x_R=m,\quad
 \sum_{R\in\mathcal R}x_R R=\sum_{C\in\mathcal C}y_C C,\quad
 x_R,y_C\in\mathbb Z_{\ge0}\right\}. \tag{15}
\]
The defect \(D_k(m,s)\) is the least integer \(h\ge0\) for which (15) is at most \(k\). Necessity follows by reading the rows and columns of a coloring. Conversely, match pieces of each size arbitrarily between the two sides. If several pieces of one column land in the same row, merge them. This leaves the column mass unchanged and cannot decrease its smallest entry. Thus repeated incidences cause no obstruction.

There is an implementation with \(O(s^2+sh)\) integer variables independent of \(m,k\), using two acyclic networks with equal total flows on each size label. In the row network, send \(m\) units from \(s\) to zero, with arcs \(j\to j-i\) labeled \(i\) for \(1\le i\le j\). In the column network, an initial arc labeled \(u\) enters state \((u,h)\) for each \(1\le u\le s\), specifying the minimum. From \((i,t)\) with \(1\le i\le s\) either advance to \((i+1,t)\) without a label or take an arc labeled \(i\) to \((i,t-i)\) if \(i\le t\). States \((s+1,t)\) flow to the sink. Minimize the total column flow. Path decomposition gives exactly (15), with any ordering of a row partition allowed. The equality constraints between the networks retain integrality requirements.

### Sharp limiting density

Let \(\rho\) be the real relaxation of (15) with \(m=1\). It is a rational number computable by a linear program of the same network size. Scaling an optimal rational solution to integers gives some block of \(T\) rows with exactly \(T\rho\) colors. Thus
\[
 \inf_m\frac{\chi_h(m,s)}m=\lim_{m\to\infty}\frac{\chi_h(m,s)}m=\rho,
 \qquad
 \lceil m\rho\rceil\le\chi_h(m,s)\le\lceil m\rho\rceil+s-1 .
\]
For the additive bound take a basic optimum of the partition formulation, with \(P\) positive row variables and \(Q\) positive column variables, \(P+Q\le s+1\) from the number of equations. Multiply by \(m\), round row multiplicities down and column multiplicities up. For each size there are enough column pieces to cover the retained rows. Discard surplus pieces, which cannot increase the defect, and use private colors for at most \(P-1\) uncovered rows. The resulting count is less than \(m\rho+Q+P-1\le m\rho+s\). Moreover \(\chi_h(m+T,s)\le\chi_h(m,s)+T\rho\). In each residue class modulo \(T\), the nonnegative excess \(\chi_h(m,s)-m\rho\) therefore eventually stabilizes, since its decreases are integral.

By linear programming duality, \(\rho\) is the largest guaranteed weight of a row when each size \(i\) is assigned a weight and every permitted column has weight at most one. The dual inequalities are exactly \(\sum_i R_i w_i\ge\rho\) and \(\sum_i C_i w_i\le1\). One may take nonnegative weights, since a submultiset of a permitted column remains permitted or empty. Replacing negative weights by zero therefore preserves the column bounds. This gives \(\sigma(s,h)=1-\rho\) in (10). The real relaxation here permits rational *multiplicities of integral patterns*, which can be cleared by replication.

### An exact finite example with 71 vertices per part

For every \(m\),
\[
 \chi_{42}(m,71)=m-\lfloor m/294\rfloor.
\]
The threshold at 294 parts is attained with 293 colors. Give all rows 42 vertices on their pair color. For the other 29 vertices, take 168 rows of type \((21,8)\), 84 of type \((20,9)\), and 42 of type \((22,7)\). The other columns are
\[
 56(21,21,21),\qquad 42(22,20,20),\qquad
 42(9,9,8,8,8,8),\qquad 6(7,7,7,7,7,7,7).
\]
The piece counts match, and each column has sum minus minimum 42. Use complete blocks and private remainders.

For the converse, assign integer weights on sizes 1 through 42 as follows.
\[
 w_i=\begin{cases}
 6i&1\le i\le8,\\
 3i+24&9\le i\le12,\\
 6i-14&13\le i\le16,\\
 3i+35&17\le i\le21,\\
 6i-28&22\le i\le29,\\
 146&30\le i\le35,\\
 147&36\le i\le42 .
 \end{cases}
\]
The minimum weight of a partition of 71 is 293, and the maximum weight of an allowed nonprivate column is 294. Here is a complete finite recurrence for the two evaluations, using only these 42 numbers. Take \(L(0)=0\), \(L(t)=\min_{1\le i\le\min(t,42)}(w_i+L(t-i))\) up to \(t=71\). Take \(U_{43}(t)=0\) for \(0\le t\le42\), then for \(i=42,\ldots,1\) and increasing \(0\le t\le42\) take \(U_i(t)=U_{i+1}(t)\) for \(t<i\) and
\[
 U_i(t)=\max\{U_{i+1}(t),w_i+U_i(t-i)\}\quad(t\ge i).
\]
These are the best weights for a budget \(t\) with pieces at least \(i\). The two outputs are \(L(71)=293\) and \(\max_i(w_i+U_i(42))=294\), the latter after separating the minimum. The accompanying checker evaluates both exactly. Private-color deletion proves the lower bound.

For \(41m/42\le k<m\) it follows that the defect is 42 if \(294k\ge293m\), and 43 otherwise. Indeed (8) excludes every smaller cap, and blocks of 42 rows from (3), padded with private rows, give the upper bound 43 throughout this range.

## The half-density boundary at every part size

The same rounded threshold has a second interpretation without the initial pairing. Put
\[
 H_0=\lfloor10s/7\rfloor+1,\qquad
 H=H_0+{\bf1}_{\,s\equiv2\pmod7\ {\rm or}\ (s\equiv6\pmod7,\ s>6)} .
\]
Then the least defect permitting **strictly fewer than \(m/2\)** colors for some number of parts is \(H\). More explicitly, writing \(M=M(s+H)\) as in (9),
\[
 \boxed{\displaystyle
 D_k(m,s)=H\qquad
 \text{for }\quad \lceil m/2\rceil-\lfloor m/M\rfloor\le k<m/2.} \tag{16}
\]
To transfer a lower bound, duplicate any \(m\)-row matrix of cap \(h\) on a disjoint palette, and add \(h\) vertices per row using one fresh color per pair. Thus
\[
 \chi_h(2m,s+h)\le 2\chi_h(m,s)+m .
\]
In particular a coloring with \(k<m/2\) gives a strict color saving at part size \(s+h\), implying \(17h>10(s+h)\). At \(h=H_0\), the difference \(17h-10(s+h)=7h-10s\) ranges from one to seven. Differences one and three correspond to \(s\equiv2,6\pmod7\), respectively. They are precisely the two obstructions of (8), except when \(s+h=15\), or \(s=6\). Increasing \(h\) by one in an obstructed case gives difference eight or ten. Hence at \(h=H\) the paired threshold for size \(s+H\) equals \(H\).

In the construction of (9) at size \(s+H\), remove all pair entries of size \(H\). This leaves \(M\) rows of size \(s\) with at most \(M/2-1\) colors. Use such blocks and pair up the remaining rows, with one private color for a last singleton if needed. Since \(H\ge s\), this proves (16).

Two exact chromatic thresholds follow for every \(m\).
\[
 \chi_9(m,6)=\lceil32m/65\rceil,\qquad
 \chi_{42}(m,29)=\lceil73m/147\rceil.
\]
The preceding duplication inequality and the two finite certificates give the lower bounds. In the 130- and 294-row constructions, remove the pair colors and halve all remaining row-type and column-type multiplicities. These are even and still match after halving, so (15) gives blocks of 65 rows with 32 colors and 147 rows with 73 colors. For a remainder \(0\le u<2t+1\), pair coloring uses \(\lceil u/2\rceil=\lceil tu/(2t+1)\rceil\) colors, giving equality.

There is also an unpaired analogue of (3). For every multiple \(m\) of 21 and every \(s\),
\[
 \boxed{\displaystyle D_{10m/21}(m,s)=\lceil3s/2\rceil+{\bf1}_{s\equiv2\pmod4}.} \tag{17}
\]
Apply (5) and the rigidity result with \(\epsilon=0,p=2,r=7\). When \(s\equiv2\pmod4\), the unrounded lower bound is an odd integer and equality is impossible. For \(s=4d+j\), \(j=0,1,2\), use \(d\) vertices per row in each seven-row group, with the remainder in triples. For \(j=3\) use counts \(3d+3,3d+2,3d+2\) on each triple. As after (4), the seven-row groups can have at most five of the larger residuals \(d+1\) and the others \(d\), giving defect at most \(6d+5\).

## Sources and scope

[Yuki Goto and Yoshio Sano, *The fashion game on complete multipartite graphs*, §4, printed p. 11](https://arxiv.org/pdf/2612.25267v1#page=11) state the regular-graph utility identity, list known cases and identify the missing explicit values. Their [Proposition 3.14](https://arxiv.org/pdf/2612.25267v1#page=8) uses whole-part groupings. The universal equality with that grouping value is not asserted there. [Wayne Goddard and Honghai Xu, §3.3, Conjecture 2](https://arxiv.org/pdf/1702.01442#page=8) discuss the related fractional problem. Here a real relaxation of the **counts** still requires every occupied cell to satisfy the outside-count inequality. It does not compute the overlap-based fractional defect in their model.

[Jun Lan and Wensong Lin, Lemma 2.1](https://arxiv.org/pdf/2106.07398#page=4) give the support bound \(M\le h+\lfloor h/(n-1)\rfloor\) for a color on \(n\ge2\) parts. The [four-part result of ElonSG, trureturing #45134](https://the-omega-institute.github.io/trureturing-mdbook/Problems/goto-sano-four-part-all-rebel.html) already establishes \(D_3(4,s)=\lceil3s/4\rceil\), contradicting the proposed whole-part value. [Tomasz Hoogendijk, *The all-rebel fashion game with three actions and equal parts*](https://github.com/TomaszHoogendijk/lean-proofs/blob/05ac636011a59e75fdf4ffab8bad7e5014272fb1/fashion-game-palomar/README.md) gives all three-action values and a general saving criterion at \(m+2=k(R+1)\), including \(m=2k-2\).

The earlier [equal-part bound, Theorem 3](../PROOF.md) gives \(D_k\ge\lceil s(3/2-k/m)\rceil\) for \(m/2\le k<m\), with exact pair-and-block constructions at \(k=m/2+m/q\) under divisibility. The pairing, the private-color deletion, and the use of weights are inherited ideas. The advance in (5) is a sharper bound between those densities, together with the independent group sizes \(2,p+1,r\), their rounding tests and the exact correction in (3). For example the older unrounded bound at \(41/42\) is \(11s/21\), whereas (1) gives \(3s/5\). This comparison concerns the indicated results and does not assert priority.

Formulas (8)–(10) and (16) determine the first possible saving and its order of growth, and (13) gives matching orders throughout the half-to-full range. [The interval extension](INTERVALS.md) gives the leading constant, the sharp exponent and the eventual exceptional residue classes immediately below each internal reciprocal endpoint. The displayed block size \(M(s)\) need not be minimal. For instance the 294-row construction improves it at \(s=71\). Formula (15) is an exact finite optimization for the remaining cases. It gives neither a general closed form for finite \(m,k,s\) nor a polynomial-time integer algorithm when all parameters vary.

## Reproducible checks

Run `python3 -B check.py` in this directory. The script uses the standard library. For each weight it computes the least row weight and the greatest column weight by integer partition recurrences, without the analytic support case divisions. It checks the threshold obstruction for sizes 1 through 400, 140 rational grids for (5), and both finite certificates at sizes 15 and 71. The unpaired tests include the 65- and 147-row blocks and sizes 1 through 500 in (16)–(17). An independent search by successive color columns computes minimum color counts for 120 small instances, including all \(3\le m\le7, 1\le s\le4,0\le h\le2s\). Columns meeting a largest remaining row can be considered first by permuting colors. Ties between equal remaining rows are removed by sorting the entries within each tied group.

The checker also constructs actual color matrices for (9) through size 180, with up to 7,998 rows, for the 294-row example, and in 3,007 parameter tests of the rounding constructions. It tests the weight in (12) near its breakpoints and the critical three- and six-entry configurations, including 112,140 three-term row splits. Those last stress tests use floating point. The analytic proof of (10) is independent of them.
