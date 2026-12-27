# Two explicit counterexamples with strictly positive denominators

These examples address the conjecture directly, independently of the general limit argument. In each case \(\widehat Q'_n>0\) everywhere on the real line. Thus the monic odd-degree distinguished polynomial has exactly one real zero, its derivative has none, and interlacing fails. The formulas use the notation of [the main proof](PROOF.md). All bounds below use only elementary inequalities and exact arithmetic.

## Laguerre, degree three

Take \(\alpha=0\), \(m=2\), \(n=3\), \(t=1/4096\), and \(\rho=(x-1)^2+t^2\). Let \(E\) denote integration against \(e^{-x}dx\) on \((0,\infty)\), and put \(y=x-1\). Then \(E[y]=0, E[y^2]=1, E[y^3]=2\). Since \(E[P_3]=0\) by clearing the denominator, write
\[
 P_3=y^3-(2+C)y^2+B y+C.
\]
Define \(I=E[1/\rho], J=E[y/\rho], h=E[y^2/\rho]=1-t^2 I\). The elementary bounds are
\[
 \frac{1}{9t}< I< \frac4t,\qquad |J|\le3,\qquad 1\ge h>1-4t>3/4.
\]
Indeed the lower bound follows by restricting to \(|y|\le t\), where \(e^{-x}\ge e^{-2}>1/9\) and \(\rho\le2t^2\). For the upper bound use the full-line Cauchy integral and \(\pi<4\). For \(J\), on \([-1,1]\) subtract the constant density \(e^{-1}\) by oddness. The remaining density difference is bounded by \(|y|\), by the mean value theorem. This part contributes at most two in absolute value. On \(y>1\) the integrand against the probability measure has absolute value at most one.

Write \(U=B-t^2\). Orthogonality to \(1,y\) for \(d\mu\) gives
\[
 (I-h)C=2h-UJ,\qquad hU=-1-2t^2J-(1+t^2)CJ.
\]
These follow by dividing \(y^3,y^4\) by \(\rho\). The second equation implies \(|U|\le2+8|C|\). The first now gives
\[
 (1/(9t)-1-24)|C|\le8,\qquad |C|<1/50.
\]
Using the second again,
\[
 |B+1|\le t^2+\frac{4t+6t^2+3(1+t^2)/50}{3/4}<1/4.
\]
The equation \(x\widehat Q_3''+(1-x)\widehat Q_3'=-3P_3\) gives
\[
 \widehat Q'_3/3=x^2-(2+C)x+3+B.
\]
Its discriminant is below \((2+1/50)^2-4(2-1/4)<0\), as required.

## Hermite, degree five

Take \(m=4\), \(n=5\), \(t=1/256\), \(\rho=x^4+t^4\). Write
\[
 M_j=\frac1{\sqrt\pi}\int_{\mathbb R}\frac{x^j e^{-x^2}}{x^4+t^4}\,dx,
 \qquad P_5=x^5-A x^3+B x.
\]
Parity gives this shape and ordinary orthogonality for the positive measure gives five simple real roots, so \(A,B>0\). Orthogonality against \(x,x^3\) yields
\[
 A=\frac{M_8-M_6M_4/M_2}{M_6-M_4^2/M_2}.
\]
The normalized Gaussian moments of orders two and four are \(1/2,3/4\). Thus \(M_4\le1\), \(M_8\le3/4\), and \(M_6=1/2-t^4 M_2\ge1/2-t^2/2\) since \(x^4+t^4\ge2t^2 x^2\). Restricting to \(|x|\le t\), where \(e^{-x^2}\ge1-t^2>1/2\) and \(x^4+t^4\le2t^4\), gives \(M_2\ge1/(6\sqrt\pi t)>1/(12t)\). Therefore
\[
 M_6-M_4^2/M_2>1/2-t^2/2-12t>3/8,
 \qquad 0<A<2.
\]
Substitution into \(\widehat Q_5''/2-x\widehat Q_5'=-5P_5\) with zero Gaussian mean gives
\[
 \widehat Q_5=x^5+a x^3+b x,\qquad
 a=(10-5A)/3>0,\qquad b=3a+5B>0.
\]
Hence \(\widehat Q'_5=5x^4+3a x^2+b>0\) everywhere on the real line.

## Reproduction

[verify.py](verify.py) checks the shifted moments, polynomial identities and rational bounds above, the [centered cubic identity](PROOF.md) and the [centered quintic bounds](centered.md). The integral estimates, limiting argument and threshold proof are analytical.

Run `python3 -IB verify.py` or `python3 -IBO verify.py` in this directory. Both modes use explicit checks and produce the same four lines.

```text
Laguerre n=3: discriminant of Q'/3 < -7299/2500
Hermite n=5: moment denominator > 59391/131072 and A < 32768/19797
Hermite n=3: cubic identity verified
Centered Hermite n=5: J1 < -7/16 and J2 + (3/2) J1 > 3/1280
```

To compare both outputs byte for byte with the block above, including its final newline, run this command in the same directory with Python 3.

```sh
python3 -IB - <<'PY'
from pathlib import Path
import subprocess
import sys

document = Path("certificates.md").read_bytes()
_, block = document.split(b"```text\n")
expected, _ = block.split(b"```\n", 1)
for mode in ("-IB", "-IBO"):
    actual = subprocess.check_output([sys.executable, mode, "verify.py"])
    if actual != expected:
        raise SystemExit(f"{mode} output differs from certificates.md")
    print(mode, "OK")
PY
```
