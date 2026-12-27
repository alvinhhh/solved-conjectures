# An exact finite formula for the gap to rounded total work

The [turnpike proof](PROOF.md) gives more than a prescribed initial action. For fixed \(m\ge2\), \(2\le a<b\), \(k=b-a\), and independent durations with short probability \(0<p<1\), start with \(N\) fresh jobs. Write \(C_N\) for the optimal expected makespan and \(V_N\) for the expectation of total work divided by \(m\) **and rounded up before averaging**. Thus \(V_N=\mathbb E\lceil(aN+kX)/m\rceil\) for \(X\sim\mathrm{Bin}(N,1-p)\).

Put \(L=ak(m-1)+1+3m^2+m\) and \(\rho=(-aN)\bmod m\), with residues in \(\{0,\ldots,m-1\}\). Then for \(N\ge L\),
\[
 C_N - V_N
  = \sum_{\ell=0}^{m-1}\binom{N-L}{\ell}(1-p)^\ell p^{N-L-\ell}\,d_{\ell,\rho}.
 \tag{4}
\]
Only multiples of \(\gcd(a,m)\) occur as \(\rho\) for fresh starts. The nonnegative coefficients require only finitely many ordinary scheduling problems of size at most \(L+m-1\), independent of \(N\). Take \(L\) untested jobs, of which \(t\in\{0,\ldots,m-1\}\) have received one unit, where \(aL-t\equiv-\rho\pmod m\), together with \(\ell\) known jobs of residual \(k\). Then \(d_{\ell,\rho}\) is the optimal expected remaining makespan in this state minus its expected rounded remaining work per machine. To compute it, use the usual finite Bellman recursion with counts by age as in the paper.

For a simple formula for which coefficients vanish, put
\[
 s_\ell=\left\lfloor\frac{(m-\ell)k+\rho}{m}\right\rfloor.
\]
Then
\[
 d_{\ell,\rho}=0\quad\Longleftrightarrow\quad
  (m-\ell-1)k+\rho<m\quad\text{and}\quad \ell s_\ell\le\rho .
 \tag{5}
\]
In particular the difference in (4) is exactly \(p^N\) times a polynomial in \(N\) on each residue class. Its degree is the largest index failing (5), unless all coefficients vanish, in which case the difference is zero. For \(k>m\) its degree is exactly \(m-1\) in every class. This follows by testing \(\ell=m-1\) in (5). When \(\rho<m-1\) we have \(s_{m-1}\ge1\) and when \(\rho=m-1\) we have \(s_{m-1}\ge2\).

## Why the coefficients are finite scheduling values

Use \(D=\varnothing\), \(\sigma=(-\rho)\bmod m\) in the stopping recursion. At a level \(\ell<m\) the known list consists of \(\ell\) copies of \(k\). The lower-bound argument begins unchanged at this level because the holding rule depends only on the number of untested jobs. The upper construction also begins there if the fresh count is at least \(F_\ell\). The coefficient states meet these requirements since \(L-t\ge F_0\). Thus \(R_\ell(L)\) equals the optimal expected idle units in each such state. Subtracting the expected rounding residue and dividing by \(m\) gives the stated \(d_{\ell,\rho}\). At levels \(\ell\ge m\) the relaxed value is precisely the rounding residue in expectation.

For all \(n>L\) the continuation recursion is mandatory, or follows by conditioning in the rounding case. Expected rounding itself satisfies the same continuation recursion. Iterating their difference for \(N-L\) tests gives (4). This argument uses the scalar value recursion. It makes no assumption about seeing a particular physical state at test \(N-L\).

## When rounding is attainable

In the coefficient state put \(U=aL-t\), \(T=\lceil U/m\rceil\). Then \(mT-U=\rho\), and \(T\ge a\). Every test outcome sequence has positive probability. Equality with the expected rounding bound requires pathwise equality for every sequence, since a deterministic optimal policy exists and every path has nonnegative gap.

On the all-short sequence the last test cannot end earlier than \(T\). Change only that last test to a long result, breaking simultaneous ties in any fixed order. Its test time is unchanged, and completion takes at least \(T+k\). Its rounded bound is
\[
 T+\left\lceil\frac{(\ell+1)k-\rho}{m}\right\rceil\le T+k .
\]
Attainment requires equality, precisely the first condition of (5), and forces the all-short last test to end at \(T\). On the all-short path the deadline is \(T+k-s_\ell\), so every known job must already have received at least \(s_\ell\) units by \(T\). Only \(\rho\) units are available besides testing, proving the other condition.

Conversely the first condition gives \(\rho\le\ell\), since \(k\ge1\). Reserve one service on each of \(\rho\) distinct known jobs in slot \(T\). Schedule the tests by the terminal packing in §3 of the proof. No work is done on newly detected long jobs through slot \(T\). On the all-short path, if \(s_\ell\ge1\) and \(\ell>0\) then the second condition forces \(s_\ell=1\) and \(\rho=\ell\). Thus every known residual fits the prescribed \(k-s_\ell\) slots, also when \(s_\ell=0\) or \(\ell=0\). For one or more long results the rounded allowance after \(T\) is at least \(k\), by the first condition. In every case all slots through \(T\) were full, so total remaining work also fits the allowance. Cyclic packing of the now deterministic jobs attains the bound on every path. This proves (5).
