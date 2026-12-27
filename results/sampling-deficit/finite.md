# The best finite multiplier and the worst relative loss

Use the notation of the [deletion proof](PROOF.md). Let \(C(N,n)\) be the least nonnegative \(c\) such that, uniformly over populations in \([0,1]\) and \(0<\delta<1\),
\[
 \Pr\left\{\sigma-s_n\ge c\sqrt{\frac{\log(3/\delta)}{2n}}\right\}\le\delta .
 \tag{6}
\]
For each population, list the nonnegative deficits \((\sigma-s_n)_+\) in decreasing order \(d_1\ge\cdots\ge d_M\) over the \(M=\binom Nn\) equally likely subsets. Then
\[
 C(N,n)^2=\max_{x\in[0,1]^N}\max_{1\le j\le M}
             \frac{2n d_j^2}{\log(3M/j)} .
\]
Indeed, when the event contains \(j\) subsets and \(j/M>\delta\), the radius in (6) is strictly larger than its limit as \(\delta\) increases to \(j/M\). Conversely any smaller positive coefficient fails for some such limit by continuity. This accounts for ties. The maxima exist by compactness and continuity of ordered finite lists.

Put \(r=N-n\), \(f=n/N\), \(q=r/N\) and \(L=\log(1/q)\). The optimal multiplier depending on fraction alone is \(B(f)=\sqrt{2f/L}\). For each \(N,n\) we have
\[
 \max_{1\le k\le r}
 \frac{2f(1-k/N)}
 {L+k^{-1}\!\left(\log 3+\sum_{j=0}^{k-1}\log\frac{1-j/N}{1-j/r}\right)}
 \le C(N,n)^2 \le (1-1/N)B(f)^2 .
 \tag{7}
\]
The upper bound is the scaled deletion estimate in the main proof. For the lower bound take \(k\) ones among zeros and require that all ones be missed. The probability is \(\binom rk/\binom Nk\) and \(\sigma^2=(k/N)(1-k/N)\). Taking \(\delta\) up to this probability from below gives the result. The term \(k=r\) alone yields
\[
 C(N,n)\ge f\sqrt{\frac{2r}{\log(3\binom Nr)}} .
\]
Hence \(C(N,n)\sim \sqrt{2/L}\) along every sequence with \(q\to0\), including a fixed number of omissions. Indeed \(\binom Nr\le(eN/r)^r\) and \(L\to\infty\).

## One omission

For \(N\ge3,\ n=N-1\) the exact constant is
\[
 C(N,N-1)=\frac{n}{N}\sqrt{\frac2{\log(3N)}}. \tag{8}
\]
To prove the upper bound let \(a_i=|x_i-\bar x|\) and order the indices by decreasing \(a_i\). Deleting \(i\) leaves sample standard deviation \(s_i\) with
\[
 \sigma^2=\frac nN s_i^2+\frac{a_i^2}{n},\qquad a_i\le\frac nN.
\]
Thus the deficits are in the same order. The largest is at most \(\sqrt n/N\) by subadditivity of the square root. For rank \(j\ge2\), \(ja_j^2\le N\sigma^2\), so \(a_j^2/n\le3\sigma^2/4\). Consequently \(s_j\ge\sigma/2\). If \(\sigma>0\),
\[
 d_j\le\frac{a_j^2}{n(\sigma+s_j)}
      \le\frac{2}{3\sqrt{jN}}\le \frac{\sqrt n}{N\sqrt j}.
\]
The middle inequality uses both bounds on \(a_j\), and the last uses \(n/N\ge2/3\). The constant case is immediate. Now \(j\log(3N/j)\ge\log(3N)\) since the function of \(j\) is increasing up to \(N\). This gives (8), with equality in the ordered bound for a single outlier. These are the only extremizers up to reflection and permutation. Ranks \(j\ge2\) are strictly suboptimal by the strict increase of \(j\log(3N/j)\), and at rank one equality forces \(a_1=n/N\), so the retained values agree at the opposite endpoint. For \(N=2\) both samples have zero variance and the answer is \(1/\sqrt{2\log 3}\).

In particular, for one omission and \(N\ge3\), the multiplier \(2/\sqrt{N-1}\) proposed in Remark 4.2 suffices exactly when
\((N-1)^3\le 2N^2\log(3N)\).
The difference \((x-1)^3/(2x^2)-\log(3x)\) has positive derivative \(1/2-1/x-3/(2x^2)+1/x^3\) for \(x\ge3\). It is negative at nine since \(\log 27>3\cdot 2(1/2+1/24)=13/4>256/81\) by the series for \(\log((1+u)/(1-u))\) at \(u=1/2\). Thus the inequality holds through nine, while the explicit counterexamples in the main proof cover every \(N\ge10\).

## Uniform asymptotics over all populations larger than the sample

For every sufficiently large sample size \(n\), the **unique population size** minimizing \(C(N,n)/B(n/N)\) over integers \(N>n\) is \(N=n+1\). In particular
\[
 \inf_{N>n}\frac{C(N,n)}{B(n/N)}
 =\sqrt{\frac{n}{n+1}\,\frac{\log(n+1)}{\log(3(n+1))}}
 =1-\frac{\log 3}{2\log n}+o(1/\log n).
 \tag{9}
\]
The exact equality for all sufficiently large \(n\) identifies the slowest approach to one. The upper bound in (7) then gives a uniform asymptotic equivalent.

To prove this, write \(R=C(N,n)^2/B(f)^2\). For \(r=1\) formula (8) gives
\((1-R)\log n\to\log 3\). For \(2\le r\le n^{1/10}\), take \(k=2\) in (7). The sum of logarithms is at most \(\log 2\) and \(L\ge(9/10)\log n\), so
\[
 R\ge\frac{1-2/N}{1+\log(6)/(2L)},\qquad
 \limsup_{n\to\infty}\sup_{2\le r\le n^{1/10}}(1-R)\log n
 \le\frac59\log 6<\log 3.
\]
For \(r>n^{1/10}\) note \(rf=rn/(r+n)\ge\tfrac12\min(r,n)\).
Choose \(k=\lfloor\sqrt{r/f}\rfloor\), so \(k/r\le1/\sqrt{rf}\) and \(kf\ge\sqrt{rf}-1\). For large \(n\) we have \(1\le k\le r/2\). Also
\[
 \sum_{j=0}^{k-1}\log\frac{1-j/N}{1-j/r}
 =\sum_{j=0}^{k-1}\log\left(1+\frac{fj}{r-j}\right)
 \le\frac{f k(k-1)}{2(r-k+1)} .
\]
Since \(L\ge f\), (7) implies
\[
 0\le1-R\le\frac{k}{N}+\frac{\log 3}{kf}+
                    \frac{k-1}{2(r-k+1)}
 =O(n^{-1/20})
\]
uniformly in this last range. Both ranges give a strictly smaller relative loss than one omission for all sufficiently large \(n\), which proves (9).

### An explicit sufficient cutoff

The minimum in (9) is unique for **every \(n\ge10{,}000\)**. We do not claim this cutoff is least. Write \(R_r=C(n+r,n)^2/B(f)^2\), \(t=\log(n+1)\) and \(a=\log 3\). By (8),
\[
 R_1=\frac{n}{n+1}\frac{t}{t+a}.
\]
For \(1\le k\le r\) put
\[
 S_k=\sum_{j=0}^{k-1}\log\left(1+\frac{fj}{r-j}\right),
 \qquad b_k=(a+S_k)/k.
\]
Since (7) gives \(R_r\ge(1-k/N)/(1+b_k/L)\), the following condition suffices for \(R_r>t/(t+a)>R_1\):
\[
                  b_k t/L+k(t+a)/N<a.
\]

First suppose \(2\le r\le9t^2\). Use \(L\ge t-\log r\), \(t>9.21\) and the following bounds.

| Omissions \(r\) | \(k\) | Upper bound for \(S_k\) | Upper bound for \(b_k t/L\) |
|---|---:|---:|---:|
| \(2\) | 2 | \(\log 2\) | \(0.896/(1-0.694/9.21)\) |
| \(3\le r\le12\) | 2 | \(\log(3/2)\) | \(0.753/(1-2.485/9.21)\) |
| \(13\le r\le31\) | 4 | \(6/10\) | \(0.425/(1-3.435/9.21)\) |
| \(32\le r\le9t^2\) | 8 | \(28/25\) | \(0.278/(1-0.722)\) |

The first two rows use \(S_2\le\log(r/(r-1))\), the others \(S_k\le k(k-1)/(2(r-k+1))\). In the last row \(\log(9t^2)/t\) decreases for \(t\ge9.21\) and is at most \(\log(9\cdot9.21^2)/9.21<6.64/9.21<0.722\). Also \(k(t+a)/N\le8(t+a)/n<0.009\), since \((t+a)/n\) decreases with \(n\). Each row therefore gives a sum below \(1.041<a\).

Now let \(r>9t^2\) and \(u=\sqrt{rf}\). Since \(t^2/n\) decreases for \(n\ge10{,}000\),
\[
 \frac ut=\left(\frac{t^2}r+\frac{t^2}n\right)^{-1/2}
 >\left(\frac19+\frac{9.22^2}{10{,}000}\right)^{-1/2}>2.88.
\]
Thus \(u>26\). Take \(k=\lfloor r/u\rfloor\). Then \(1\le k\le r/2\), \(k/r\le1/u\) and \(kf\ge u-1\). The estimate preceding this section gives
\[
 1-R_r\le\frac{k}{N}+\frac{a}{kf}+\frac{k-1}{2(r-k+1)}
 \le\frac1u+\frac{a+1/2}{u-1}.
\]
Consequently
\[
 t(1-R_r)<\frac{1+1.6(26/25)}{2.88}
 =0.925<0.98<\frac{a}{1+a/t}\le t(1-R_1).
\]
This proves strict separation for all remaining population sizes.

All decimal bounds here can be checked with rational arithmetic. Write \(x=2^e y\), \(1\le y<2\), and use the same expansion for \(y\) and for \(2\). With \(z=(y-1)/(y+1)\),
\[
 0\le\log y-2\sum_{j=0}^{8}\frac{z^{2j+1}}{2j+1}
 \le\frac{2z^{19}}{19(1-z^2)}.
\]
In particular \(9.21<\log 10001<9.22\), \(1.098<a<1.099\), \(\log 6<1.792\) and \(\log(9/2)<1.506\).

The [two-omission calculation](two.md) determines the exact constant when \(n=N-2\).
