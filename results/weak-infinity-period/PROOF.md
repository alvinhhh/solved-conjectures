# Eventual periodicity of the weak infinity-catenary degree

Let $a=(a_1,\ldots,a_k)$ be any list of positive integers with $k\ge2$, $A=\sum_i a_i$, and $P$ any positive common multiple of $A,a_1,\ldots,a_k$. Put $t=P/A$, $d_i=P/a_i$. Use all nonnegative integer factorizations of $n$, meaning vectors $z$ with $a\cdot z=n$. Let $m(z)=\max_i z_i$. The weak infinity weight of an edge from $u$ to $v$ is

$$w(u,v)=\max(m(u),m(v))-\max_i\min(u_i,v_i).$$

Write $c(n)$ for the least nonnegative integer threshold at which the edges of weight at most the threshold connect the fiber. Use zero for fibers of size at most one.

**Theorem.** The function $c$ is eventually periodic with period $P$. More precisely, for $n>A(3P+2PA)$ we have $c(n+P)\le c(n)$. The bound starts monotonicity and need not start periodicity. For a single generator $c$ is identically zero.

### Connecting to a translated copy

Fix $n$ above the stated bound and a threshold $h$ connecting the old fiber of $n$. The translation $Tz=z+t\mathbf 1$ from that fiber to the new one of $n+P$ preserves all edge weights. Its image consists exactly of the vectors with every coordinate at least $t$. Call a new vector attached if it is connected at threshold $h$ to this image. If the new fiber is nonempty the old one is also nonempty, by removing $d_i$ at a peak $i$.

Any new vector $v$ with at least two coordinates at least $2P$ is attached. Keep a peak $i$ fixed and choose a different large coordinate $j$. For each $\ell$ with $v_\ell<t$ transfer $a_\ell t$ units from $j$ into $a_jt$ units at $\ell$. This preserves the value. The source loses at most $At=P$ units and remains at least $P$. Each recipient ends between $t$ and $t+P\le2P$. The original and new vectors therefore share a maximum at the same height, yielding a zero-weight edge into the image.

Now take a remaining new vector with peak $i$. Its peak exceeds $3P+2PA$ because $a\cdot v\le A m(v)$. Write it as $B_i z=z+d_i e_i$ for an old vector $z$. If $h\ge P$, the edge from $B_i z$ to $Tz$ suffices, since both maxima are at most $m(z)+P$ and the common maximum is at least $m(z)$.

### Following a path out of the corner

Suppose $h<P$. Call an old vector narrow if all its coordinates except $i$ are below $2P$. Every narrow vector $u$ has $u_i>3P+2PA$. An old vector outside this corner exists. If necessary, choose any $j\ne i$ and exchange $2Pa_j$ copies at $i$ for $2Pa_i$ at $j$. The former cost is at most $2PA$.

Along a path in the old fiber from $z$ to a vector outside, stop at the first exit. On each traversed edge from a narrow $u$ to $u'$, an index witnessing the common maximum must have both entries at least $u_i-h>2P$. The only possibility is $i$. Increasing that coordinate on both ends by $d_i$ increases the common maximum by $d_i$ and each individual maximum by at most $d_i$. The lifted edge still has weight at most $h$. At the first exit $u'_i>2P$ and some other coordinate is at least $2P$. Thus $B_i u'$ is attached by the first step, and so is $B_i z$.

This proves connectivity at $n+P$. Taking $h=c(n)$ gives the inequality. On each of the finitely many residue classes modulo $P$ the nonnegative integers $c(n)$ eventually form a nonincreasing sequence. Each such sequence stabilizes. Taking the largest of the finitely many starting points proves eventual periodicity.
