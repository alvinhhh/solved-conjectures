# Primary conjugacy in the Kauffman monoid

This addresses the two relations $\sim_p$ and $\sim_p^*$ in the Kauffman case of [Araújo et al., Problem 7.3](https://arxiv.org/pdf/2301.04252v3). The proofs use the nonnegative loop-count model of [Lau and FitzGerald](https://doi.org/10.1080/00927870600651414). For the other relations see [the classification](PROOF.md).

Write a diagram as $x=c^mD$ where $m\in\mathbb N_0$ and $D$ is a planar noncrossing pair matching of $n$ top and $n$ bottom vertices, with no free circles. In a stack, each newly formed internal circle contributes one $c$. Use rectangular diagrams $a\to b$ as auxiliary objects, with $a$ top and $b$ bottom vertices. Products read from top to bottom. Write $1_a$ for the parallel strings on $a$ vertices. Rank counts top-to-bottom strings. A rank-$r$ matching has a unique decomposition $D=uv$ through $r$, where $u:n\to r$ and $v:r\to n$ both have rank $r$ and no circles. The order of through strings is forced by planarity.

A primary step $x\sim_p y$ means $x=fg$ and $y=gf$ for two **square** elements $f,g\in K_n$. Write $\sim_p^*$ for its transitive closure.

## 1. Classification of the transitive closure

Glue the bottom to the top in order to form an annulus. Let $s(x)$ count essential circles and $t(x)$ count contractible circles, **including** the $m$ already recorded by $x$. It suffices to remember counts. Write $L=s+t$.

**Theorem.** For $n\ge1$,
$$
 x\sim_p^* y\quad\Longleftrightarrow\quad
 (s(x),t(x))=(s(y),t(y)).
$$
Here $s(x)=\lim_{j\to\infty}\mathrm{rank}(x^j)$. Thus an entirely combinatorial test uses the eventual rank and the total number $L$ of connected components after closure, including stored circles. Every pair in one class is joined by at most $n-s$ primary steps.

The possible labels are $0\le s\le n$ with $s\equiv n\pmod 2$, and $t\ge0$ with $t\ge1$ if $s=0$. For $n=0$ the monoid of scalars is commutative, with labels $(0,m)$ for all $m\ge0$.

### Necessity and computation of the invariants

For any rectangular $U:a\to b,V:b\to a$, closures of $UV$ and $VU$ have the same two counts. One can draw the two rectangles in sectors of an annulus and move the cut from one interface to the other. Erasing an internal circle in a rectangular stack and adding it to the scalar count preserves the two counts since that circle is contractible. In particular square primary steps preserve the labels.

Ranks are submultiplicative in the sense $\mathrm{rank}(UV)\le\min(\mathrm{rank}(U),\mathrm{rank}(V))$. Power ranks stabilize, and the eventual ranks of $UV$ and $VU$ agree by
$$
 (UV)^{j+1}=U(VU)^jV,\qquad (VU)^{j+1}=V(UV)^jU.
$$
Starting with $x=c^muv$ of rank $r<n$, pass temporarily to $c^mvu\in K_r$. This strictly reduces the object size and preserves both closure counts and eventual rank. Repeat until reaching $c^d1_s$, including $s=0$ if needed. At full rank planarity forces the identity matching. Its closure has $s$ essential circles and $d$ contractible circles, and its eventual rank is $s$. This proves the rank formula and supplies a terminating computation with at most $\lfloor n/2\rfloor$ reductions. It does not yet give square witnesses.

### Square witnesses for positive rank

For every $j\ge3$ choose $p_{j,j-2}:j\to j-2$ with a single top hook $(1,2)$ and $q_{j,j-2}:j-2\to j$ with a single bottom hook $(2,3)$. All remaining strings are through, in order. In the middle row of $q_{j,j-2}p_{j,j-2}$ the path $1,2,3$ joins the first incoming and outgoing strings, while all others continue straight through. Thus this product is exactly $1_{j-2}$, with no circle. Compose the $p$'s downward and the $q$'s in reverse order to define $p_{n,r},q_{n,r}$ for $r\ge1$ of the correct parity, using identities for $r=n$. Then
$$
 q_{n,r}p_{n,r}=1_r,\qquad
 E_{n,r}(z)=p_{n,r}zq_{n,r},\qquad
 E_{n,r}E_{r,s}=E_{n,s}\quad(s\ge1).
$$
Each $E$ is a multiplicative injection, so it transports any square primary step in $K_r$ to one in $K_n$. It need not be unital.

If $0<r<n$ and $x=c^muv$, put $p=p_{n,r},q=q_{n,r}$. Both factors in
$$
 x=(c^m u q)(p v)\ \sim_p\ (p v)(c^m u q)=E_{n,r}(c^m v u)
$$
belong to $K_n$. Apply the same procedure to the smaller element, transporting every new step by $E_{n,r}$. If the terminal size $s$ is positive the common representative is $E_{n,s}(c^t1_s)$, independent of the intermediate ranks.

### Rank zero, including zero stored circles

If $n\ge2$ is even, put $p=p_{n,2},q=q_{n,2}$ and let $a:2\to0$, $b:0\to2$ be the unique circle-free matchings. Then $ba=c1_0$ and $ab$ is the rank-zero generator in $K_2$. We use the representative
$$
 C_n(0,t)=E_{n,2}(c^{t-1}ab).
$$
For any rank-zero $x=c^muv$ with $u:n\to0,v:0\to n$, the overlay $vu=c^k1_0$ has $k\ge1$ circles and $t=m+k$. Choose any outermost arc of $v$ (one not nested under another). Open it into two through strings, obtaining $v':2\to n$ with $bv'=v$. This is planar precisely because the chosen arc is exposed. Deleting this edge from the overlay opens one circuit into a path, so $v'u=c^{k-1}a$. Consequently
$$
 x=(c^m u b q)(p v')\ \sim_p\ (p v')(c^m u b q)
 =c^{m+k-1}pabq=C_n(0,t).
$$
This works even for $m=0$. Factoring instead through a perfect matching on both sides of the middle row would always cost at least one circle. The identity $E_{n,r}E_{r,2}=E_{n,2}$ ensures that this representative is independent of whether the rank-zero stage was reached inside a smaller even $K_r$.

Each positive-rank compression costs one step and reduces the current object size by at least two. A final rank-zero normalization costs at most one step at size at least two. Thus each element reaches its representative in at most $(n-s)/2$ steps. The representatives realize every stated label, and $s=0$ requires $t\ge1$ because a closed nonempty matching has a component. This completes the proof.

### Power ranks, loop drift and path length

Write $M(z)$ for the stored exponent of $z$ after evaluation. With $x=c^muv$ of rank $r<n$ and $z=c^mvu$, for every $j\ge0$ one has
$$
 x^{j+1}=c^m u z^j v,\qquad
 \mathrm{rank}(x^{j+1})=\mathrm{rank}(z^j),\qquad
 M(x^{j+1})=m+M(z^j).
$$
Indeed $u$ and $v$ attach only distinct through strings at the interfaces, leaving all connectivity of the inner diagram intact. Thus the number of rectangular compressions to full rank equals
$$
 d(x)=\min\{j\ge0:\mathrm{rank}(x^j)=s(x)\}.
$$
Each compression, including the last to size zero if present, costs at most one square primary step. Hence the distance between two elements in a class is at most $d(x)+d(y)$. It is at least $|d(x)-d(y)|$ by the interlacing power inequalities above. Also
$$
 M(x^{j+1})-M(x^j)=t(x)\qquad(j\ge d(x)),
$$
by iterating the exponent recurrence down to $c^t1_s$. In particular the class invariant is equivalently the pair of eventual rank and eventual loop increment. For related work on the sequences of powers see [rStation paper 158](https://rstation.ai/problems/math/papers/158). The argument here does not use its results.

## 2. A one-step criterion by cutting each input separately

The next test needs no enumeration of pairs of putative factors. It matches two lists constructed independently from the given diagrams.

For a circle-free matching $D$ of rank $r$ retain any subset of its top hooks and any subset of its bottom hooks subject to the following rule on each row. If a hook is retained, every vertex strictly inside its interval must also belong to a retained hook. Equivalently, the deleted hooks can be opened successively from the outside. The unretained vertices, including the original through endpoints, are called exposed.

Let $k$ top and $l$ bottom vertices be exposed. The retained hooks give two unique circle-free half-diagrams
$$
 A:n\to k,\qquad B:l\to n
$$
by connecting exposed vertices to the other row in order. Remove the retained hooks and renumber the exposed vertices of $D$ in order to form $R:k\to l$. Compute $BA=c^i S$ with $S:l\to k$ circle-free. Record $(k,l,R,S,i)$, keeping $A,B$ if witnesses are desired. By construction $D=A R B$ exactly, with no newly created circles. There are $(n-r)/2$ hooks on each row, hence at most $2^{n-r}$ records before removing duplicates.

**Theorem.** Let $x=c^mD$, $y=c^hF$. Then $x\sim_p y$ iff the two lists contain records
$$
 (k,l,R,S,i)\quad\text{for }D,\qquad (l,k,S,R,j)\quad\text{for }F
$$
with
$$
 m-j=h-i\ge0.
$$

**Proof.** Suppose $x=fg,y=gf$ and split $f=c^a A H$ through its rank $k$, $g=c^b C B$ through its rank $l$. Then $A:n\to k,H:k\to n,C:n\to l,B:l\to n$ are circle-free halves of full possible rank. The top hooks of $A$ and the bottom hooks of $B$ survive in $D$ and satisfy the retention rule, since a through endpoint cannot lie under a hook. Likewise $C,H$ give a valid choice in $F$. Write
$$
 HC=c^j R,\qquad BA=c^i S.
$$
The outside halves have no hooks on the rows facing the residual rectangle. Attaching them cannot create a circle or identify two endpoints of that rectangle. Thus $D=A R B,F=C S H$ with exactly the two indicated records, $m=a+b+j$ and $h=a+b+i$.

Conversely let $A,B$ and $C,H$ be the chosen halves for $D$ and $F$, respectively. Then $BA=c^i S$ and $HC=c^j R$. With $d=m-j=h-i\ge0$ take $f=c^d A H$ and $g=C B$. Direct stacking gives $fg=x$ and $gf=y$. All arguments allow either intermediate rank to be zero. $\square$

For a deterministic lookup, discard records of $D$ with $i>h$ and of $F$ with $j>m$. Compare the keys $(k,l,R,S,m+i)$ for $D$ against the keys of $F$ with its ranks and rectangles exchanged and last entry $h+j$. Equal keys give precisely the condition in the theorem. Sorting these keys takes polynomial time per record in $n$ and the input scalar bit lengths, with at most $2^{n-\mathrm{rank}(D)}+2^{n-\mathrm{rank}(F)}$ records in total. This is also a witness algorithm. For unequal inputs, both $k,l$ must lie between $\max(\mathrm{rank}(D),\mathrm{rank}(F))$ and $n-2$ because a full-rank factor is central.

**Counting witnesses.** Keeping all records with multiplicity, the exact number of ordered pairs $(f,g)$ giving $fg=x,gf=y$ is the sum of $m-j+1$ over matching pairs of records satisfying the theorem. For each such pair the only remaining choice is how to split the scalar $d=m-j$ between $f$ and $g$, and the rank decompositions of the two factors recover both records and that split uniquely. In a group of equal lookup keys, $j$ is fixed by the last coordinate, so the sum can be computed by multiplying the two multiplicities by $m-j+1$.

## 3. Small cases and failure of transitivity

For $n=0,1,2$ primary conjugacy is equality. The only possible nonscalar matching for $n=2$ is $ab$, with $(ab)^2=cab$, so this case is commutative too.

For all $n\ge3$ let $e_i$ be the rank-$n-2$ matching with the hook $(i,i+1)$ on both rows. Then
$$
 e_1=(e_1 e_2)e_1\ \sim_p\ e_1(e_1 e_2)=c e_1 e_2
       =(e_1 e_2)e_2\ \sim_p\ e_2(e_1 e_2)=e_2.
$$
Yet $e_1\not\sim_p e_2$. Both factors would have to have rank $n-2$ by the preceding bound. In the cut criterion all hooks must be retained, giving $i=j=1$ while $m=h=0$. Hence primary conjugacy is transitive exactly for $n\le2$. The two-step bound $n-s=2$ is sharp for these examples. For the maximum distance in a class see [the diameter calculation](DIAMETER.md).

For $n=3$ every nonscalar matching is indexed by its top and bottom hook positions $a,b\in\{1,2\}$. Its label is $(1,m+[a=b])$. Distinct nonscalar inputs with hook pairs $(a,b),(a',b')$ are primary iff the labels agree and their common second coordinate is at least $[a=b]+[a'=b']$, by the unique possible rank-one cuts. Scalars are isolated.
