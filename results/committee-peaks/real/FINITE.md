# Finite interval proof for c = 1/4

For every even \(4\le m\le158\), \(1\le k<m/2\), and real
\(0\le x\le4/5\), the certificate gives
\[
\log B_{m/2}-(1+w/\lambda)\log(B_k/W_k)>1/125000.
\]
Here \(B_j=\binom mj\), \(B_{-1}=0\), \(D_j=B_j-B_{j-1}\),
\(\lambda=\log(m/(m-k))\), \(w=-\log(1-x)\), and all logs are natural.
Set \(y=x(1-x)/(4m)\), \(G_0=1\), \(G_1=x\),
\(G_j=xG_{j-1}+(j-1)yG_{j-2}\), and \(W_k=\sum_{j=0}^k D_jG_j\).

## Endpoint reduction

All terms are nonnegative. For \(2\le j\le m/2\),
\(xG_{j-2}\le G_{j-1}\), so
\[
G_j\le [x+(j-1)(1-x)/(4m)]G_{j-1}\le G_{j-1}.
\]
Also \(G_1\le G_0\). The recurrence gives the formal exponential generating
function \(\exp(xt+yt^2/2)\) by differentiation in \(t\). Differentiating
in \(x\) gives \(G'_j=jG_{j-1}+j(j-1)y'G_{j-2}/2\), hence for \(j\ge2\)
\[
(1-x)G'_j=j(G_{j-1}-G_j)+j(j-1)(1-x)G_{j-2}/(8m)\ge0
\quad (j\le m/2).
\]
Thus \(W_k\) is nondecreasing and \(1\le W_k\le B_k\) since the
\(D_j\) are positive and telescope. On any closed interval \([a,b]\),
the nonnegative loss \(\log(B_k/W_k)\) is bounded above at \(a\), and
the positive multiplier is bounded above at \(b\).

At \(a=p/q\), put \(Q=4mq\), \(H_j=Q^jG_j(a)\). Then \(H_0=1\),
\(H_1=4mp\), and
\[
H_j=4mp\big(H_{j-1}+(j-1)(q-p)H_{j-2}\big).
\]
Starting with \(N_0=1\), the update \(N_j=QN_{j-1}+D_jH_j\)
gives exactly \(Q^j W_j(a)\). This computes all needed losses at
one endpoint in a single pass.

## Integer logarithms

Write \(S=2^{64}\). For a rational \(u\ge1\) extract \(u=2^e v\),
\(1\le v<2\), by bit lengths and one comparison. For \(1\le v\le2\)
(including the separate evaluation of \(\log 2\)) set
\(z=(v-1)/(v+1)\in[0,1/3]\). Use
\(\log v=2\sum_{j\ge1,\ j\ \mathrm{odd}} z^j/j\).
After 22 terms the omitted part scaled by \(S\) is at most
\(2S\,3^{-45}/(1-1/9)<1\), checked in the script.

Let \(Z=\lfloor Sz\rfloor\), \(P_1=Z\), and
\(P_{j+1}=\lfloor P_j Z/S\rfloor\). The deficit
\(Sz^j-P_j\) lies in \([0,2j-1)\) by induction. Each multiplication
adds less than two units, one from truncating the factor (since
\(P_j/S\le1\)) and one from flooring the product, while the previous
deficit is multiplied by \(z\le1\). Thus \(\lfloor P_j/j\rfloor\)
underestimates \(Sz^j/j\) by less than three units.
The doubled sum is a lower bound with error at most \(6\cdot22+1=133\).
Adding \(e\) times the lower bound for \(S\log 2\) gives the full
lower bound, with \(133(e+1)\) added for the upper bound. The ratio
one is handled exactly.

## Coverage and strict test

For an interval let \(C,L\) be lower bounds on \(S\log B_{m/2}\)
and \(S\lambda\), and \(U,A\) upper bounds on \(Sw(b)\) and
\(S\log(B_k/W_k(a))\). With \(L>0\), the true gap multiplied by
\(S\) is at least
\[
C-(1+U/L)A=\frac{CL-(L+U)A}{L}.
\]
Accept only if the integer numerator is positive. Record the floor
of this quotient for a uniform lower bound.

At depth \(d\), index \(i\) denotes
\([4i/(5\cdot2^d),4(i+1)/(5\cdot2^d)]\). Starting at \((i,d)=(0,0)\),
every unresolved pair is passed to both halves. The left child reuses
the parent's loss bound. The right child recomputes it at the midpoint.
This covers the entire closed interval by induction. The script also
checks the sum of accepted lengths for every pair in units of
\((4/5)2^{-48}\). An unresolved interval at depth 48 raises an exception.

## Reproduction

Run from this directory with Python 3 and its standard library. The saved expected output is [results.txt](results.txt).

```sh
python3 -IB finite.py > normal.txt &&
python3 -IBO finite.py > optimized.txt &&
cmp normal.txt results.txt && cmp optimized.txt results.txt
```

Both modes gave the saved output in `results.txt` on Python 3.15.2.
There were 3,081 pairs and 78,053 accepted intervals counted across pairs,
with maximum depth 14. The minimum recorded integer was 147608296551426
at \((m,k,i,d)=(70,31,7,7)\). Since
\(125000\cdot147608296551426>2^{64}\), the stated strict bound follows.
This minimum describes the interval bounds, not an optimizer of the
underlying function. The option `--max-m` changes the inclusive even cutoff.
The numerical margin above refers to the default run only.
