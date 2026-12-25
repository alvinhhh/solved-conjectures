# The smallest spread reachable under the doubling rule

[Overview and verification](README.md)

**Priority correction · 25 December 2026.** [JuryBu’s earlier solution](https://github.com/JuryBu/swarm_math/blob/9772cfb8e32d08bc250e318656766a9b3f06dee7/results/58_freudenberg_schurenberg_doubling_spread_q4_lean4/README.md) of Freudenberg and Schürenberg’s fourth question in §6 gives the same minimum spread for every number of fields. It also treats the rule that forbids emptying a field. We missed this 23 December result in our original search and have removed the entry from the count of original resolutions.

Tom Freudenberg and Torben Schürenberg ask in [§6, fourth question](https://arxiv.org/html/2612.34504v1#S6) how close one can get to equal counts when a fair distribution is unreachable. Their Theorem 2 decides fairness. We use it **after dividing out the full initial gcd** and show how to miss fairness by just one additional unit on this scale.

## Formula

Start with positive integer counts $d$ on $k\ge3$ fields. A move replaces two counts $0<x\le y$ by $2x,y-x$. The spread is the maximum count minus the minimum. Put

$$
g=\gcd(d),\qquad a=d/g,\qquad n=\sum_i a_i=qk+t,\qquad 0\le t<k.
$$

Let $r$ count the odd entries of $a$. Define a test $F$ as follows.

* For $t=0$, require $q$ to be a power of two, including $1$.
* For $t>0$, require $r\ge t$ if $q$ is even, and $r\ge k-t$ if $q$ is odd.

The minimum reachable spread, allowing a path of length zero, is

$$
\boxed{\quad
\begin{cases}
0 & F\text{ holds and }t=0,\\
g & F\text{ holds and }t>0,\\
2g & F\text{ fails}.
\end{cases}
\quad}
$$

For example, $(2,2,24)$ and $(4,4,20)$ have the same total, the same odd part of the gcd and the same number of odd fields. Their minima are respectively $2$ and $4$.

## Reduction to positive paths

Every entry remains a multiple of $g$, and scaling by $g$ in either direction preserves legal moves. It suffices to work with $a$. A zero is permanently locked. Once it occurs, some count is at least $\lceil n/(k-1)\rceil\ge2$, since $n\ge k$. So moves with $x=y$ cannot help to attain spread below two. All moves constructed below have $x<y$.

For $t>0$ the fair target has gcd one and contains $t$ copies of $q+1$ and $k-t$ copies of $q$. Its odd count gives exactly the second test. For $t=0$ its odd gcd part must be one, so $q$ must be a power of two. This suffices for the parity test too, since either $q$ is even or $n=k$ and every field already has one token. Thus Theorem 2 of the [source](https://arxiv.org/html/2612.34504v1) gives the first two cases, and a lower bound of two in the third. We construct a target of spread at most two in that last case.

We use the source's constructive Lemmas 4.3–4.7. All targets below are multisets. To retire a field means to leave it untouched for the rest of the path.

## One odd target

Suppose the current positive state has odd total $S$, gcd one and at least three fields. Prescribe one odd target $o\ge1$ and positive even targets in $\{o-1,o+1\}$ summing, with $o$, to $S$. This target is reachable.

Adapt Algorithm 2 in §4.5 of the source by retiring the even targets in increasing order. With $l\ge3$ active fields, let $e$ be the smallest remaining even target.

1. Use Lemma 4.6 to get a field $P$ with one token. Of the other active fields choose the two largest, with counts $U\le V$.
2. While $U<e$, double $U$ at the expense of $V$.
3. Put $D=U-e$. If $D>0$, use Lemma 4.3 with $P=1$ as the bank and $V$ as the reserve to remove exactly $D$ from $U$. Retire the field now holding $e$. The bank ends at a power of two, including $1$ if $D=0$.

The point of the order is that the active total is at least $le-1$, since $o\ge e-1$. **Only if the loop is needed**, each of the $l-3$ fields outside $P,U,V$ has at most $e-1$ tokens. Thus

$$
U+V\ge le-1-1-(l-3)(e-1)=3e+l-5\ge3e-2 .
$$

This sum stays constant during the loop. Before each doubling $U\le e-1$ gives $V\ge2e-1>U$. The loop ends with $e\le U\le2e-2$ and $V\ge e$. In particular $V>D-1$, even if now $V<U$. If the loop was skipped, the initial order $V\ge U$ gives the same reserve condition. Also $U>D$, as required for binary absorption.

The active total remains odd. After a retirement the active gcd divides a power of two and the odd total, so it is one. This justifies each new use of Lemma 4.6. On the last pair one count is a power of two and the targets differ by one. Lemma 4.4(c) reaches this fair pair. The same last step suffices when starting with just two fields if one already has a power of two.

## Two odd targets

Let the initial gcd be one, the total $N$ even and $k\ge3$. Prescribe odd $u\le v$ with $v-u\in\{0,2\}$ and $k-2$ positive even targets in $\{v-1,v+1\}$. Assume their total including $u,v$ is $N$ and

$$
N\ge 2u+2(k-2).
$$

There are at least two odd fields. If all fields are odd, then $k$ is even and at least four. A constant state would be all ones, impossible since $N\ge2k-2>k$. Make one move on unequal odd counts. It produces even fields and leaves at least two odd ones. The odd gcd part is invariant, so the gcd is still one.

Use Lemma 4.7 to get a field $Z$ holding two without decreasing the number of odd fields. Pick two odd fields $P,Y$. Use the measuring cup of Lemma 4.5 with $Z$ to bring $P$ to $u$. If $P$ is too large, send two tokens at a time from $P$ to $Y$. If $P$ is too small, then $u\ge3$. Some field outside $Z,P$ must have at least three tokens, since otherwise

$$
N<u+2(k-1)\le2u+2(k-2).
$$

Use such a field to send two tokens to $P$ and repeat as needed. Each completed transfer restores the cup and preserves all parities.

Retire $P$. The remaining total is odd and the gcd divides $Z=2$, so it is one. The previous construction applies with odd target $v$, including the last-pair case when $k=3$.

## Choosing the targets

Suppose $F$ fails. Then $n\ge2k$. Indeed for $k\le n<2k$ the fair state has only ones and twos and requires $2k-n$ odd entries. There are enough since $n\ge r+2(k-r)$. The case $n=k$ is already fair.

If $n/k$ is not an even integer, take $o=q$ for odd $q$ and $o=q+1$ for even $q$. Then $o\ge3$ and $|n-ko|<k$. Let $p=1$ for odd $n$ and $p=2$ for even $n$. The numbers $n-ko$ and $k-p$ have the same parity, so $|n-ko|\le k-p$. Use $p$ copies of $o$ and $k-p$ even targets, of which

$$
A=\frac{n-ko+k-p}{2}
$$

equal $o+1$ and the rest equal $o-1$. This is an integer in $[0,k-p]$ and the total is $n$. Use the one-odd construction for $p=1$. For $p=2$, use the two-odd construction with $u=v=o$, since every other target is at least two.

Finally, if $n/k=q$ is an even integer, it is not a power of two, so $q\ge6$. Take $u=q-1$, $v=q+1$ and $k-2$ copies of $q$. These total $n$ and $kq\ge2(q-1)+2(k-2)$. The two-odd construction again applies. All targets have spread at most two, proving the formula.

## One and two fields

One field has spread zero. For two fields $(x,N-x)$, set $z_j=2^jx\bmod N$. The minimum is

$$
\min_{0\le j<N}|N-2z_j|.
$$

On unequal positive counts the first coordinate becomes either $2x$ or $2x-N$, according to which field pays. At equality the next unordered state is $(0,N)$, with spread $N$ represented by residue zero. This state is locked. The first $N$ residues exhaust the orbit before repetition or absorption. This is the elementary two-field dynamics of the source. The target argument concerns $k\ge3$.
