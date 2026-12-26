# Exact first moments

For a uniform successful word of length $n\ge1$ let
\[
 O_n=\sum_{j=1}^n\frac{1}{2j-1},\qquad
 b_n=\frac{(2n-2)!!}{(2n-1)!!},
\]
where $0!!=1$. In the notation of [the joint enumeration](PROOF.md),
\[
 \boxed{\mathbb E A=\frac{n-O_n}{2},\qquad
        \mathbb E P=1-b_n,\qquad
        \mathbb E D=\frac{n+O_n}{2}-2+b_n.}
\]
In particular, the expected ascent count is $n/2-\tfrac14\log n+O(1)$, and the expected descent count is $n/2+\tfrac14\log n+O(1)$.

**Plateaus.** A uniform matching on $[2n]$ has expected number of adjacent pairs one, since there are $2n-1$ potential pairs, each present with probability $1/(2n-1)$. The plateau count excludes an adjacent pair beginning at the last opener. If there are $d$ closers after the last opener, each is equally likely to be its mate. Using the count by $d$ in Section 3 of the joint enumeration, the number of matchings in which the last opener begins an adjacent pair is
\[
 \sum_{d=1}^{n}\frac{(2n-d-1)!}{2^{n-d}(n-d)!}
 =(n-1)!\sum_{j=0}^{n-1}\binom{n+j-1}j\,2^{-j}
 =(2n-2)!!.
\]
The last equality follows by tossing a fair coin until either heads or tails has appeared $n$ times. The probability heads wins with exactly $j$ tails is $\binom{n+j-1}j 2^{-n-j}$, and the sum is $1/2$ by symmetry.

**Ascents.** For $i<n$ let $m_i=h_i+1-h_{i+1}$ be the number of down steps immediately after $U_i$ and before the next up step. Put $m_n=h_n$. Conditional on the path, the two ranks at $i,i+1$ are independent uniforms on $[h_i],[h_{i+1}]$. Hence
\[
 \Pr(a_i<a_{i+1}\mid H)=\frac{h_{i+1}-1}{2h_i}=
 \tfrac12(1-m_i/h_i).
\]
The first equality also holds when $h_{i+1}=h_i+1$, since a next rank $s$ always has exactly $s-1$ admissible preceding ranks strictly below it. In a uniform matching of this path, $m_i/h_i$ is the probability that $U_i$ is paired within its immediately following run of down steps, all of which are available to it in the right-to-left procedure. Thus if $V$ counts edges containing no opener strictly between their endpoints, $\mathbb E A=(n-\mathbb E V)/2$. Here $m_n/h_n=1$ accounts for the final edge in this sum.

For a potential edge $(j,j+d)$ with gap $d\ge1$, the intervening $d-1$ vertices must all be paired to distinct vertices strictly before $j$. This is possible only for $d\le n$. Write $(a)_{\underline b}=a(a-1)\cdots(a-b+1)$ with $(a)_{\underline 0}=1$. The expected contribution to $V$ from gap $d$ is
\[
 \frac{\sum_{j=1}^{2n-d}(j-1)_{\underline{d-1}}}
 {(2n-1)(2n-3)\cdots(2n-2d+1)}
 =\frac{1}{d}\frac{2^d(n)_{\underline d}}{(2n)_{\underline d}}
 =:\frac{q_{n,d}}{d}.
\]
Indeed the numerator counts injections and the reciprocal denominator is the probability of any $d$ prescribed disjoint pairs. The sum in the numerator is $(2n-d)_{\underline d}/d$ by the hockey-stick identity.

Put $v_n=\sum_{d=1}^n q_{n,d}/d$. For $n\ge2$, set $q_{n-1,n}=q_{n,n+1}=0$. The ratios
\[
 \frac{q_{n-1,d}}{q_{n,d}}=\frac{2(n-d)(2n-1)}{(2n-d)(2n-d-1)},
 \qquad \frac{q_{n,d+1}}{q_{n,d}}=\frac{2(n-d)}{2n-d}
\]
give
\[
 \frac{q_{n,d}-q_{n-1,d}}{d}
 =\frac{q_{n,d}}{2n-d}-\frac{q_{n,d+1}}{2n-d-1}
 \qquad(1\le d\le n).
\]
This telescopes to $v_n-v_{n-1}=1/(2n-1)$. As $v_1=1$, $\mathbb E V=v_n=O_n$. The descent formula now follows from $A+D+P=n-1$, and the estimates follow from $O_n=H_{2n}-\tfrac12 H_n$ for the ordinary harmonic numbers. $\square$
