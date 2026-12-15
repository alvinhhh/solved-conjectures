# With positive detection width only binary antipodal pairs attain the joint bound

[Chen and Yeung, §§III–IV and VII](https://arxiv.org/pdf/2611.18156) · [Finite check](verify.py)

Let $C\subseteq Q^n$ have at least two words, as assumed in §II of the paper, where $Q$ is any finite alphabet of size $q\ge2$. Write $B_r(x)$ for a closed Hamming ball. Let $c\ge0$ and $s=c'\ge1$ be integers. Assume $C$ corrects $c$ errors and detects the next $s$ weights. By Theorem 3.4 this means
$$B_c(x)\cap B_{c+s}(y)=\varnothing\qquad(x,y\in C,\ x\ne y).$$

**Theorem.** Equality in the joint bound holds exactly when $q=2$, $n=2c+s+1$ and $C$ consists of two words differing everywhere. Such a pair is the binary repetition code up to relabelling the two symbols separately in each coordinate.

**Proof.** Write $V_r=\sum_{j=0}^r\binom nj(q-1)^j$, the common size of a radius-$r$ ball, obtained by choosing the changed positions and then their new symbols. The bound is
$$|C|V_c+(V_{c+s}-V_c)\le q^n.$$
For each $x\in C$, the correction balls of all codewords and the ring $B_{c+s}(x)\setminus B_c(x)$ are disjoint. At equality they fill the space. In particular every codeword has the **same ring**, the complement of the union of the correction balls. This is the partition in Chen and Yeung's Lemma 4.1.

Fix distinct $x,y\in C$ and any position $i$. Since $x\notin B_{c+s}(y)$, there are at least $c$ positions other than $i$. Change $x$ in exactly $c$ such positions, obtaining $z$. Then $d(y,z)>c+s$. Now replace $z_i=x_i$ by **any** symbol $a\ne x_i$, obtaining $z'$. As $s\ge1$, the word $z'$ belongs to the common ring, so $d(y,z')\le c+s$.

The last change strictly decreased distance to $y$. It follows that $x_i\ne y_i$ and $a=y_i$. Every alternative to $x_i$ is therefore the same symbol. The alphabet is binary, and each word other than $x$ must be its unique complement.

For binary complements $d(y,w)=n-d(x,w)$ for every $w$. Applying this to $z$ and $z'$ gives $n-c>c+s$ and $n-c-1\le c+s$, hence $n=2c+s+1$.

Conversely, for two binary complements of that length, $B_c(x)$ and $B_{c+s}(y)$ partition the space, in either order. Thus the decoding requirement holds and $V_c+V_{c+s}=2^n$, exactly equality for two codewords. This recovers Theorem 4.3. $\square$

The argument uses the positive detection range at the step into the common ring. For $s=0$ one has the ordinary perfect-code problem instead.
