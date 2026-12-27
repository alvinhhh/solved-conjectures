# Sharpness for lengths 1 and \(k+1\)

Let \(p\) be the short probability. Consider a uniform threshold, valid for every \(0<p<1\) and every state, for optimality of the current least-accrued-time decision followed by an optimal continuation.

**For \(k\ge2\) the exact threshold is \(k(m-1)+1\).** Sufficiency follows from [the exchange argument](PROOF.md#1-holding-known-work-back). To see necessity, take \(N=k(m-1)\ge m\) fresh jobs and a known job of residual \(k\). LAT omits the known job in the first slot. It cannot finish before time \(k+1\), irrespective of subsequent decisions.

Instead, run the known job in each of the first \(k\) slots and test \(m-1\) fresh jobs alongside it. If \(X\) results are long, the remaining work is \(kX\). Every work-conserving continuation therefore has expected makespan at most
\[
                  k+kN(1-p).
\]
At \(p=1-1/(2kN)\) this is at most \(k+1/2\). This strict loss for LAT occurs in a state reached with positive probability even if initially all jobs are fresh. Start with \(N+m\) fresh jobs. Exactly one long result in the forced first batch has probability \(m(1-p)p^{m-1}>0\) and gives the stated example up to labels.

The sufficient condition has a local version. If \(r\) is the maximum known residual, taken as zero when there are none, at least \(m\) fresh jobs and more than \(r(m-1)\) fresh jobs suffice. In the exchange proof the known job can coincide with at most \(r(m-1)\) tests.

**For \(k=1\) LAT is optimal in every state.** Here every known job finishes in one more slot. If an optimal first slot uses a known job while omitting a fresh one, exchange that known service with the first future service of the omitted job. The known job never occurs again in the original schedule. Hide the advanced test result until the original test time. The two virtual states then coincide. Fill any avoidable vacancies by the work-conserving domination argument in [the main proof](PROOF.md). Repeat until every fresh job that fits runs first. Since all known residuals equal one, this is precisely a LAT decision. In this case \(m\) is the first count at which a full batch of \(m\) fresh jobs is feasible.
