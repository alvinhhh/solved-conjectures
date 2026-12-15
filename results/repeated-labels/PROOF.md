# A second move of the first label saves a factor of order at least √d

Ruben Becker, Adrián Gómez-Brandón, Gonzalo Navarro and Nicola Prezza, [*Tight Asymptotic Bounds on the Size of Order Graphs*](https://arxiv.org/pdf/2610.39311v2#page=14), Open problem 5, ask whether Theorem 6 survives repeated labels and whether repetitions can ever reduce the minimum number of edges.

**The answers are no and yes.** For every $d\ge3$ there is a complete graph in the repeated-label model with at most
$$
  5\cdot 2^{d-1}+d-5
$$
edges, even with vertex-simple witnesses. The designated label comes first, can occur once more, and is the only possible repeat. In particular dimension 153 suffices for a strict saving. We do not seek the first such dimension.

## 1. What must be beaten

The vertices are permutations of $[d]$. An edge $(v,a)$ moves $a$ to the front of $v$, preserving the order of the other letters. We exclude self-loops. A requirement is a nonempty set $U$ and a specified $x\in U$. Its witness uses precisely the label set $U$, with $x$ first or last.

With no repetitions, for any level $m=|U|$, the last edge determines $U$ and both possible endpoint labels. Indeed, the target starts with the labels in reverse order. Thus each $U$ needs at least $\lceil m/2\rceil$ last edges and different sets need disjoint ones. This is the total-edge consequence of [Theorem 6](https://arxiv.org/pdf/2610.39311v2#page=4),
$$
  |E|\ \ge\ \binom dm\lceil m/2\rceil.
$$
The theorem also bounds a subset of the edges, so violating the total bound suffices. At a central level this is $\Omega(2^d\sqrt d)$ by Stirling's formula.

The authors identify the difficulty when $x$ comes first and later recurs. Only the most recent occurrence survives in the final order. They also report small exhaustive searches from [Arroyuelo et al., *The Ring*](https://aidanhogan.com/docs/ring-graph-wco.pdf) that found no improvement. We use the recurrence to merge histories from different choices of $x$.

## 2. Put the label back in order

For $P\subseteq[d]$ write $C(P)$ for the decreasing list of $P$ followed by the increasing list of its complement. Moving a new letter larger than all of $P$ to the front of $C(P)$ gives $C(P\cup\{a\})$, where $a$ is the new letter.

Split $U\setminus\{x\}$ into the increasing lists $A$ of smaller labels and $H$ of larger labels. Start with all letters except $x$ in increasing order, followed by $x$. Perform these moves in order.

1. Move $x$.
2. Move the letters of $A$ in order.
3. If $A$ was nonempty, move $x$ again.
4. Move the letters of $H$ in order.

There are no loops. The first label starts at the back, and consecutive moves differ. By the end of step 3 the order is $C(A\cup\{x\})$, identifying a list with its set. This holds also when $A$ is empty. Every remaining move uses a canonical order, independently of which member of the current set was originally marked. The word has length at most $|U|+1$.

Take the union of the edges of these walks for all requirements. The following bounds count distinct edges.

* There are at most $d$ starting moves.
* For fixed $x$, a move in step 2 is determined by the nonempty subset of $[x-1]$ processed up to and including that move. Its largest member moved last. The sum over $x$ is at most $\sum_{x=1}^d (2^{x-1}-1)=2^d-1-d$.
* A move in step 3 is determined by $x$ and the nonempty set $A$, giving the same bound.
* In step 4 a move of $a$ starts at $C(P)$ for some nonempty $P\subseteq[a-1]$. This again gives at most $2^d-1-d$ edges. Better still, $C(P)=C(P\setminus\{1\})$ because 1 lies at the junction of the two lists if selected. Thus the number is at most $\sum_{a=2}^d 2^{a-2}=2^{d-1}-1$.

Even the coarser estimates give at most $3\cdot2^d-3$ edges. In dimension 224 the strict comparison
$$
 3\cdot2^{224}<57\binom{224}{113}
$$
already disproves the bound for walks. This comparison and the general walk construction are formalized. The following adjustment removes any dependence on whether a path may revisit a vertex.

## 3. Vertex-simple paths

Use a different start only if $A=\{1\}$. Choose $y=\min([d]\setminus\{1,x\})$, possible since $d\ge3$. Start with $y,1$, then the remaining letters other than $x$ in increasing order, then $x$. After moving $x$ and then 1, we are at the standard state beginning $1,x,y$. Thus only two edges per $x>1$ may be added.

After the start, the first letters of the visited vertices are all different except possibly the two occurrences of $x$. If $|A|\ge2$, the suffix following the first $x$ is increasing, whereas the second $x$ is followed by a decreasing pair. If $A=\{a\}$ with $a>1$, the letters after the two occurrences of $x$ are respectively 1 and $a$. For $A=\{1\}$ they are $y$ and 1 by the adjustment.

Returning to the start would put $x$ last. Since its latest move, all $d-1$ other letters must then have moved. This can occur in step 2 only with $x=d$ and all smaller letters selected, or in step 4 only with $x=1$ and all larger letters selected. In either case the start is standard and its increasing prefix of length $d-1\ge2$ has become decreasing. This excludes the last possible return.

The sharpened count, including the extra starts, is
$$
 d+2(2^d-1-d)+(2^{d-1}-1)+2(d-1)=5\cdot2^{d-1}+d-5.
$$
At $d=153$ this is strictly less than $39\binom{153}{77}$. Both numerical comparisons can be checked with integer factorials in [verify.py](verify.py). The central-level estimate in §1 gives a saving by a factor of at least order $\sqrt d$ in all sufficiently large dimensions. This argument uses the bidirectional permission to put the recurring label first. It makes no claim about a rule requiring that label to occur only at the end.
