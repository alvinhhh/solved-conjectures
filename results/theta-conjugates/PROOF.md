# At most three $\theta$-palindromic $\theta$-conjugates

Let $\Sigma$ be an alphabet and let $\theta$ be an antimorphic involution of $\Sigma^*$, so that $\theta(xy)=\theta(y)\theta(x)$ and $\theta(\theta(x))=x$. A word $x$ is *fixed*, or a $\theta$-palindrome, if $\theta(x)=x$. The $\theta$-conjugates of a word $v$ are the words $\theta(y)x$ with $v=xy$, where $x$ and $y$ may be empty.

**Theorem.** If $v\ne\theta(v)$, then at most three distinct $\theta$-conjugates of $v$ are $\theta$-palindromes. Three are attained, already over a three-letter alphabet.

**Earlier work.** Currie, Maity and Rampersad [1] proved the bound five, proved the sharp bound three when $v$ is a square, and gave the example used in Section 7. The AFTD entry OP-4089 [2] proved the bound four and proved that $v$ has at most three factorizations $v=xuu$ with $x$ fixed and $u$ nonempty. The new issue here is the exclusion of four. Lemmas 4.2 and 4.4 of [1] credit Mahalingam et al. for the necessary cut condition and the uniqueness statement in Lemma 1. Lemma 4.3 of [1] gives the converse cut condition. Lemma 2 is a special case of a lemma in [1]. All the facts that are used are proved below.

## 1. Cuts

Since $\theta$ is injective and maps the empty word to itself, it maps letters to nonempty words. Hence $|\theta(x)|\ge|x|$ for every $x$, and applying this twice gives $|\theta(x)|=|x|$. So $\theta$ restricts to an involution $\tau$ of $\Sigma$, and $\theta(x)$ is obtained by reversing $x$ and applying $\tau$ to every letter. In particular $\theta$ commutes with ordinary reversal, and a word is fixed if and only if its reverse is fixed.

Fix $v\neq\theta(v)$, let $W$ be the ordinary reverse of $v$, and let $n=|W|=|v|$. Then $W$ is not fixed and $n\ge1$. Positions are numbered from $0$, the letter of $W$ at position $i$ is $W(i)$, and $W[s,t)$ is the factor on the positions $s\le i<t$. It is empty if $s=t$. A factor $W[s,t)$ is fixed exactly when
$$W(i)=\tau(W(s+t-1-i))\qquad(s\le i<t).$$

Let $v=xy$ with $|y|=k$, where $0\le k\le n$. Put $Y=W[0,k)$ and $X=W[k,n)$, the reverses of $y$ and $x$. The reverse of $\theta(y)x$ is $X\theta(Y)$, and $\theta(X\theta(Y))=Y\theta(X)$. So $\theta(y)x$ is fixed if and only if
$$X\theta(Y)=Y\theta(X).\tag{1}$$

* Suppose $2k\le n$. If (1) holds, then $Y$ is a prefix of $X$. Write $X=YZ$. Then (1) reads $YZ\theta(Y)=Y\theta(Z)\theta(Y)$, so it is equivalent to $Z=\theta(Z)$. Thus $W=YYZ$ with $Z=W[2k,n)$ fixed.
* Suppose $2k>n$ and put $J=n-k$. If (1) holds, then $X$ is a prefix of $Y$. Write $Y=XZ$. Then (1) reads $X\theta(Z)\theta(X)=XZ\theta(X)$, so again $Z=\theta(Z)$. Thus $W=XZX$ with $|X|=J$ and $Z=W[J,n-J)$ fixed.

If $k=0$ or $k=n$, then $Z=W$, which is not fixed. So every fixed $\theta$-conjugate of $v$ comes from a number of one of the following two kinds.

* A *square cut* is an integer $k$ with $1\le k\le n/2$ such that $W(i)=W(i+k)$ for $0\le i<k$ and $W[2k,n)$ is fixed. The last factor is empty if $k=n/2$.
* A *middle cut* is an integer $J$ with $1\le J<n/2$ such that $W(i)=W(i+n-J)$ for $0\le i<J$ and $W[J,n-J)$ is fixed.

Each cut determines one $\theta$-conjugate, so the number of distinct fixed $\theta$-conjugates of $v$ is at most the number of square cuts plus the number of middle cuts. The case $k=n/2$ is counted only as a square cut.

**Lemma 1.** There is at most one middle cut.

*Proof.* Let $J<K$ be middle cuts and put $s=K-J$. For $0\le i<J$ we have $i+s<K$, so the two border conditions give
$$W(i)=W(i+n-J)=W((i+s)+n-K)=W(i+s).$$
Thus $W(i)=W(i+s)$ whenever $0\le i<i+s<K$. The factor $W[n-K,n)$ is a copy of $W[0,K)$, so it has the same property. Let $0\le i<J$. The interval $[J,K)$ has $s$ elements, so it contains some $m=i+ts$ with $t\ge1$. Then $W(i)=W(m)$. Since $J\le m<n-J$, we also have $W(m)=\tau(W(n-1-m))$. Finally $n-1-m$ and $n-1-i=(n-1-m)+ts$ both lie in $[n-K,n)$, so $W(n-1-m)=W(n-1-i)$. Hence $W(i)=\tau(W(n-1-i))$ for $0\le i<J$. Applying $\tau$ gives the same relation for $n-J\le i<n$, and it holds for $J\le i<n-J$ because $W[J,n-J)$ is fixed. So $W$ is fixed, a contradiction. $\square$

## 2. Periods

Let $I$ be an interval of positions and let $q\ge1$. We say that $I$ has period $q$ if $W(i)=W(i+q)$ whenever $i$ and $i+q$ are both in $I$. This is no condition if $q\ge|I|$. If $I$ has period $q$, then $W(i)=W(j)$ for all $i,j\in I$ with $i\equiv j\pmod q$. Periods pass to subintervals. We use three facts.

**(P1)** If $I$ has periods $p$ and $q$ and $|I|\ge p+q$, then $I$ has period $\gcd(p,q)$.

*Proof.* This is a weak form of the Fine and Wilf theorem. We use induction on $p+q$. The case $p=q$ is trivial, so let $p<q$ and $I=[s,t)$. Let $i$ and $i+q-p$ be in $I$. If $i\ge s+p$, then $W(i)=W(i-p)=W(i-p+q)$. If $i<s+p$, then $i+q<t$ and $W(i)=W(i+q)=W(i+q-p)$. So $I$ has period $q-p$, and induction applies to $p$ and $q-p$. $\square$

**(P2)** If $I$ has period $q$, and a subinterval $I'$ with $|I'|\ge q$ has a period $g$ dividing $q$, then $I$ has period $g$.

*Proof.* Let $i,i+g\in I$. Since $|I'|\ge q$, there are $j,j'\in I'$ with $j\equiv i$ and $j'\equiv i+g\pmod q$. Then $j\equiv j'\pmod g$, and $W(i)=W(j)=W(j')=W(i+g)$. $\square$

**(P3)** If the intervals $I$ and $I'$ have period $g$ and $|I\cap I'|\ge g$, then $I\cup I'$ has period $g$.

*Proof.* Let $i,i+g\in I\cup I'$. If they are not both in $I$ and not both in $I'$, then one is in $I\setminus I'$ and the other in $I'\setminus I$. All of $I\cap I'$ then lies strictly between them, so $|I\cap I'|\le g-1$, a contradiction. $\square$

If $k$ is a square cut, then $[0,2k)$ has period $k$.

**Lemma 2.** Let $a<b$ be square cuts. Then $[2a,n)$ has period $2(b-a)$.

*Proof.* Put $h=2(b-a)$, let $2a\le i<i+h<n$ and put $j=2a+n-1-i$. Then $2b=2a+h\le j<n$. Since $W[2a,n)$ and $W[2b,n)$ are fixed, $W(i)=\tau(W(j))$ and $W(j)=\tau(W(2b+n-1-j))=\tau(W(i+h))$. Hence $W(i)=W(i+h)$. $\square$

**Lemma 3.** Let $a<b$ be square cuts. If $g\ge1$ divides both $a$ and $b$, then $[0,b)$ does not have period $g$.

*Proof.* Suppose it does. By (P2), $[0,2b)$ has period $g$, since it has period $b$. Put $h=2(b-a)$. By Lemma 2 the interval $[2a,n)$ has period $h$, and its subinterval $[2a,2b)$ has length $h$ and period $g$, where $g$ divides $h$. So $[2a,n)$ has period $g$ by (P2), and $[0,n)$ has period $g$ by (P3). Let $S$ be the $g$-periodic sequence on $\mathbb Z$ that agrees with $W$ on $[0,n)$. Since $W[2a,n)$ is fixed, $S(i)=\tau(S(2a+n-1-i))$ for $2a\le i<n$. These are at least $h\ge g$ consecutive integers $i$ and both sides are $g$-periodic in $i$, so the relation holds for all $i\in\mathbb Z$. As $g$ divides $2a$, we get $S(i)=\tau(S(n-1-i))$ for all $i$. So $W$ is fixed, a contradiction. $\square$

**Lemma 4.** Let $b<c$ be square cuts and let $P$ be the least period of $[0,n)$. If $[0,n)$ has a period $g$ that divides $c$ or $c-b$, then $P$ divides $g$ and $b<P$.

*Proof.* We have $P\le g\le c\le n/2$, so $P$ divides $g$ by (P1) and the minimality of $P$. Suppose $P\le b$. Then $[0,2b)$ has periods $b$ and $P$ and length at least $b+P$. By (P1) it has period $\gcd(b,P)$, and by (P2) so does $[0,n)$. Minimality gives $\gcd(b,P)=P$, so $P$ divides $b$. As $P$ divides $c$ or $c-b$, it divides $c$ in both cases. This contradicts Lemma 3 for $b<c$. $\square$

## 3. Three square cuts

**Proposition 5.** Let $a<b<c$ be square cuts and put $h=2(b-a)$. Then $h$ is the least period of $[0,n)$, $h$ divides $c$, and $b<h$.

*Proof.* It is enough to prove the following.

> $(\ast)$ The interval $[0,n)$ has a period $g$ that divides both $h$ and $c$.

Indeed, if $(\ast)$ holds and $P$ is the least period, then Lemma 4 shows that $P$ divides $g$ and $b<P$. So $P$ divides $h$ and $0<h<2b<2P$, which gives $h=P$. As $P\mid g\mid h$, also $g=h$, and $h$ divides $c$.

By Lemma 2, $[2a,n)$ has period $h$.

**Case 1, $c\ge2b$.** The interval $[2a,2c)$ has periods $h$ and $c$, and its length is $2c-2a\ge c+2b-2a=c+h$. By (P1) it has period $g=\gcd(h,c)$. By (P2), $[2a,n)$ and $[0,2c)$ have period $g$. By (P3), $[0,n)$ has period $g$, which is $(\ast)$.

**Case 2, $c<2b$.** Put $e=c-b$, so $0<e<b$, and put $R=[b,b+c)=[b,2b+e)$. Note that $b+c<2c\le n$. For $b\le j<2b$ we have $j-b<b<c$, and the square cuts $b$ and $c$ give $W(j)=W(j-b)=W(j-b+c)=W(j+e)$. So
$$R\text{ has period }e.\tag{2}$$

*Case 2a, $2a\ge b$.* The interval $[2a,b+c)$ lies in $R$ and in $[2a,n)$, so it has periods $e$ and $h$. Its length is $2b+e-2a=e+h$. By (P1) it has period $g=\gcd(e,h)$. By (P2), $R$ and $[2a,n)$ have period $g$, and by (P3) so does $[b,n)$. Since $W[0,c)=W[c,2c)$ and $c>b$, the interval $[0,c)$ has period $g$. It meets $[b,n)$ in $[b,c)$, which has $e\ge g$ elements. So $[0,n)$ has period $g$ by (P3). As $g$ divides $e=c-b$, Lemma 4 gives $b<P\le g\le e<b$, a contradiction.

*Case 2b, $2a<b$.* Put $d=b-2a$. Then $0<d<b$, $h=b+d$ and $c=b+e$.

If $d=e$, then $h=c$. The intervals $[0,2c)$ and $[2a,n)$ have period $c$ and meet in $2c-2a>c$ elements, since $2a<b<c$. By (P3), $[0,n)$ has period $c$, and $(\ast)$ holds with $g=c=h$.

Suppose $d\neq e$ and put $g=\gcd(d,e)$, so $g\le e<b$. We show below that

* (i) $R$ has period $g$, and
* (ii) if $\pi$ is the $g$-periodic sequence on $\mathbb Z$ with $\pi(i)=W(b+i)$ for $0\le i<g$, then $\pi(i)=\pi(i-b)$ for at least $g$ consecutive integers $i$.

This gives a contradiction as follows. By (i) and the square cut $b$,
$$W(i)=\pi(i-b)\quad(b\le i<b+c),\qquad W(i)=\pi(i)\quad(0\le i<b).\tag{3}$$
By (ii) and $g$-periodicity, $\pi$ has period $b$, so it has period $g'=\gcd(g,b)$. Then $W(i)=\pi(i)$ for all $0\le i<c$, because $W(i)=\pi(i-b)=\pi(i)$ for $b\le i<c$. So $[0,c)$ has period $g'$. But $g'$ divides $b$ and $e$, so it divides $c$. This contradicts Lemma 3 for $b<c$.

It remains to prove (i) and (ii). In (ii) we may use (3), which depends only on (i).

*Suppose $e<d$.* (i) Let $b+2a\le j<2b+e-d$. Then $2a\le j-b<b$ and $j+d<2b+e=b+c<n$. The square cut $b$ and the period $h=b+d$ of $[2a,n)$ give $W(j)=W(j-b)=W(j-b+h)=W(j+d)$. So $[b+2a,2b+e)$ has period $d$. It lies in $R$, so it also has period $e$, and its length is $b-2a+e=d+e$. By (P1) it has period $g$, and by (P2) so does $R$.

(ii) Let $2a+e\le i<\min(b,b+2e-d)$. Then $c<2b+e\le i+h<2b+2e=2c\le n$. The period $h$ of $[2a,n)$ and the square cut $c$ give $W(i)=W(i+h)=W(i+h-c)=W(i+d-e)$. Here $b=2a+d\le i+d-e<b+c$. By (3), $\pi(i)=\pi(i+d-e-b)=\pi(i-b)$. Since $b-2a=d$, the number of such $i$ is $\min(d-e,e)$, which is a positive multiple of $g$.

*Suppose $d<e$.* (i) Let $2a\le i<c$. Then $i+h<c+h=2c-(e-d)<n$, so $W(i+h)=W(i)=W(i+c)$, by the period $h$ of $[2a,n)$ and the square cut $c$. With $j=i+h$ this says $W(j)=W(j+e-d)$ for $2b\le j<2c-(e-d)$, so $[2b,2c)$ has period $e-d$. Now $[2b+d,2c)$ is the translate by $h$ of $[b,b+2e-d)$, and $b\ge2a$. So the period $h$ of $[2a,n)$ shows that $[b,b+2e-d)$ also has period $e-d$. It lies in $R$ because $2e-d<b+e$, so it has period $e$. Its length is $e+(e-d)$. By (P1) it has period $\gcd(e,e-d)=g$, and by (P2) so does $R$.

(ii) Let $b\le i<b+e-d$. Then $i\ge2a$ and $2b+d\le i+h<2b+e=b+c<n$, so $W(i)=W(i+h)$. By (3), $\pi(i-b)=\pi(i+h-b)=\pi(i+d)=\pi(i)$. The number of such $i$ is $e-d$, which is a positive multiple of $g$. $\square$

**Corollary 6.** There are at most three square cuts.

*Proof.* Let $a<b<c<d$ be square cuts. Proposition 5 for $a,b,c$ says that the least period of $[0,n)$ divides $c$, so it is at most $c$. Proposition 5 for $b,c,d$ says that the least period is $2(c-b)$ and is greater than $c$. This is a contradiction. $\square$

Corollary 6 is proved in [2]. The short proof above is included so that the argument is self-contained.

## 4. The periodic extension

**Proposition 7.** If there are three square cuts, then there is no middle cut.

The proof takes this section and the next two. Let $a<b<c$ be square cuts, let $J$ be a middle cut, and put
$$h=2(b-a),\qquad A=2a,\qquad r=n-2c\ge0.$$
By Proposition 5, $h$ is the least period of $[0,n)$, $h$ divides $c$ and $b<h$. Let $S$ be the $h$-periodic sequence on $\mathbb Z$ that agrees with $W$ on $[0,n)$. A positive period of $S$ is a period of $[0,n)$, so $S$ has no positive period less than $h$, and every positive period of $S$ is a multiple of $h$.

We use the following principle several times. A relation $S(i)=S(i+p)$ or $S(i)=\tau(S(p-i))$, with $p$ an integer, has $h$-periodic sides. If it holds for $h$ consecutive integers $i$, then it holds for all $i\in\mathbb Z$.

**Claim 1.** $0<2A<h$.

*Proof.* Put $d=b-A$. Then $h=b+d$, and $d>0$ because $b<h$. For $0\le i<b$ the square cut $b$ gives $S(i)=S(i+b)=S(i+b-h)=S(i-d)$. So $[0,b)$ has period $d$. Suppose $d\le a$. Then $[0,2a)$ has periods $a$ and $d$ and length at least $a+d$, so by (P1) it has period $g=\gcd(a,d)$. Since $2a\ge d$ and $2a<b$, (P2) shows that $[0,b)$ has period $g$. But $g$ divides $a$ and $b=d+2a$, contradicting Lemma 3 for $a<b$. So $d>a$, and $h=b+d=2a+2d>4a=2A$. $\square$

**Claim 2.** For all $i\in\mathbb Z$,
$$S(i)=\tau(S(n+A-1-i)).\tag{4}$$

*Proof.* Since $W[A,n)$ is fixed, (4) holds for $A\le i<n$. The number of these $i$ is $n-A\ge2c-A\ge2h-A>h$. $\square$

**Claim 3.** The relation $S(i)=\tau(S(n-1-i))$ does not hold for $h$ consecutive integers $i$.

*Proof.* Otherwise it holds for all $i$. Together with (4) it gives $S(i)=\tau(S(n+A-1-i))=S(n-1-(n+A-1-i))=S(i-A)$ for all $i$. So $A$ is a period of $S$, which is impossible since $0<A<h$. $\square$

## 5. The lengths

**Claim 4.** $n-2J<h$ and $r<h$.

*Proof.* Since $W[J,n-J)$ is fixed, the relation in Claim 3 holds for the $n-2J$ integers $J\le i<n-J$. So $n-2J<h$. Next, $W[2c,n)$ is fixed, so $S(i)=\tau(S(2c+n-1-i))$ for $2c\le i<n$. As $h$ divides $c$, this is again the relation in Claim 3, now for $r$ consecutive integers. So $r<h$. If $r=0$ there is nothing to prove. $\square$

**Claim 5.** $J<h$ and $c=h$.

*Proof.* The middle cut gives
$$S(i)=S(i+n-J)\qquad(0\le i<J).\tag{5}$$
Suppose $J\ge h$. Then $n-J$ is a period of $S$, so it is a multiple of $h$. As $c$ is also a multiple of $h$, the number $2(n-J)-2c$ is a multiple of $2h$. But $2(n-J)-2c=(n-2J)+r$, and $0<(n-2J)+r<2h$ by Claim 4. This is a contradiction, so $J<h$. Hence $2c\le n=2J+(n-2J)<3h$. As $c$ is a positive multiple of $h$, we get $c=h$. $\square$

Put $q=n-J-c=c+r-J$, so that $n-J=c+q$.

**Claim 6.** $0<q<c$ and $A<J<c$.

*Proof.* By Claim 5, $J<h=c$, so $q>r\ge0$. By Claim 4, $2J>n-h=c+r$. Hence $J>c/2=h/2>A$ by Claim 1. Also $q=c+r-J<(c+r)/2<c$, because $r<h=c$. $\square$

## 6. The contradiction

We first show that
$$S(i)=S(i+q)\qquad(0\le i<J+A).\tag{6}$$
For $0\le i<J$ this is (5), since $n-J=c+q$ and $S$ has period $c$. Let $A\le i<J+A$ and put $k=J+A-1-i$, so $0\le k<J$. Then $n+A-1-i=k+n-J=k+c+q$. By (4) and the case already proved,
$$S(i)=\tau(S(k+c+q))=\tau(S(k+q))=\tau(S(k)),\qquad S(i+q)=\tau(S(k+c))=\tau(S(k)).$$
So (6) holds for $A\le i<J+A$. Since $A<J$, the two ranges cover $0\le i<J+A$.

Next we show that
$$S(i)=S(i+A)\qquad(0\le i<c+q).\tag{7}$$
Let $J\le i<n-J=c+q$. Since $W[J,n-J)$ is fixed, $S(i)=\tau(S(n-1-i))$. By (4) at $n-1-i$, we have $\tau(S(n-1-i))=S(n+A-1-(n-1-i))=S(i+A)$. So (7) holds for $J\le i<c+q$. As $J<c$, it holds for $c\le i<c+q$, and by the period $c$ it holds for $0\le i<q$. If $q\ge J$, this proves (7). If $q<J$, let $q\le i<J$ and assume that (7) holds for all smaller nonnegative integers. Both $i-q$ and $i-q+A$ lie in $[0,J+A)$, so (6) and the assumption give
$$S(i)=S(i-q)=S(i-q+A)=S(i+A).$$
By induction (7) holds for all $0\le i<c+q$.

The range in (7) contains $c=h$ consecutive integers, so $A$ is a period of $S$. This is impossible since $0<A<h$. Proposition 7 is proved. $\square$

## 7. End of the proof and sharpness

*Proof of the bound.* If there are three square cuts, then there are exactly three by Corollary 6, and there is no middle cut by Proposition 7. Otherwise there are at most two square cuts, and there is at most one middle cut by Lemma 1. In both cases there are at most three cuts, so $v$ has at most three distinct fixed $\theta$-conjugates. $\square$

*Sharpness.* This is Example 4.7(2) of [1]. Let $\theta$ exchange $a$ and $b$ and fix $c$, where now $a,b,c$ are letters, and let
$$v=(bac^4bac^2)^2=bac^4bac^2bac^4bac^2.$$
Here $n=20$. We have $\theta(ba)=ba$, so $\theta$ reverses the order of the blocks in a product of blocks $ba$ and powers of $c$. The word $v$ begins with $b$ and $\theta(v)=(c^2bac^4ba)^2$ begins with $c$, so $v\ne\theta(v)$. Three cuts $v=xy$ are as follows.

| $\lvert y\rvert$ | $x$ | $y$ | $\theta(y)x$ |
|---|---|---|---|
| $1$ | $bac^4bac^2bac^4bac$ | $c$ | $c\,ba\,c^4\,ba\,c^2\,ba\,c^4\,ba\,c$ |
| $6$ | $bac^4bac^2bac^2$ | $c^2bac^2$ | $c^2\,ba\,c^2\,ba\,c^4\,ba\,c^2\,ba\,c^2$ |
| $10$ | $bac^4bac^2$ | $bac^4bac^2$ | $c^2\,ba\,c^4\,ba\,ba\,c^4\,ba\,c^2$ |

Each word in the last column is unchanged when the order of its blocks is reversed, so it is fixed. The three words begin with $cb$, $c^2bac^2b$ and $c^2bac^3$ respectively, so they are distinct. Thus three is attained. $\square$

## 8. A primitive witness for every involution

There is also a primitive example for each given $\theta$ on an alphabet containing at least two letters. Here a primitive word is one that is not a proper power. This strengthening is a separate written argument.

Choose distinct letters $a,b$ and first use ordinary reversal. The word $s=abbbbbabbbabbbbbabb$ has length 19 and differs from its reverse. Cutting **after** 9, 13 and 18 letters and moving the reversed suffix to the front gives respectively

| Prefix length | Output |
|---|---|
| 9 | $bbabbbbbababbbbbabb$ |
| 13 | $bbabbbabbbbbabbbabb$ |
| 18 | $babbbbbabbbabbbbbab$ |

These are three distinct ordinary palindromes.

For the prescribed involution, use the letter map $\tau$ from Section 1. Encode each letter $x$ by the pair $E(x)=x\tau(x)$ and concatenate the pairs. Each pair is fixed by $\theta$, so $\theta(E(u))=E(u^R)$ where $u^R$ is the ordinary reverse. Reading the first letter of each pair recovers $u$. Hence $E(s)$ is nonfixed, and its cuts after 18, 26 and 36 letters give the encodings of the three distinct palindromes above.

The length of $E(s)$ is 38. Any proper power of that length has period 2 or 19. Positions 0 and 2 carry distinct letters, ruling out period 2. Positions 0 and 4 also differ, but positions 19 and 23 both carry $\tau(b)$. This rules out period 19, so $E(s)$ is primitive.

## References

[1] J. Currie, A. Maity and N. Rampersad, *Palindromes, conjugates, antimorphisms, and periodic even functions*, [arXiv:2612.29551v1](https://arxiv.org/abs/2612.29551v1).

[2] AFTD, entry OP-4089, December 2026, <https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4089/>.
