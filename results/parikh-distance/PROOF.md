# Two words at distance six less than their length

[Question and verification](README.md)

Fix $a<b<c<d$. Write $[p]_w$ for the number of increasing tuples of positions spelling $p$ in $w$. We omit the subscript for the word under discussion. The Parikh matrix has ten entries above its diagonal. They count the scattered occurrences of

$$
a,\ b,\ c,\ d,\ ab,\ bc,\ cd,\ abc,\ bcd,\ abcd.
$$

Indeed, multiplying on the right by the matrix for letter $i$ adds column $i$ to column $i+1$. These are exactly the new occurrences ending at the appended letter. The identity matrix starts the recurrence with empty-pattern count one. Thus two words have the same matrix precisely when all ten counts agree.

## The class

Let $u\ge1$ be an integer and put $N=2u+5$. We claim that the two words

$$
\begin{aligned}
W &= b\,a\,b^{u+3}c^2\,d\,c^{2u}b^u\,a\,b\,c\,d\,c^2,\\
V &= b^2\,a\,b\,c\,d\,c^u b^{2u}\,a\,b^2c^{u+3}\,d\,c
\end{aligned}
$$

are all the words with the following counts.

$$
\begin{aligned}
[a]=[d]&=2,\\
[b]=[c]=[ab]=[cd]&=N,\\
[bc]&=N^2-2(u+1)^2,\\
[abc]=[bcd]&=N^2-2(u+1)(u+2),\\
[abcd]&=N^2-2(u+2)^2.
\end{aligned}
\tag{1}
$$

Label every $b$ by the number $P$ of earlier $a$'s, and every $c$ by the number $Q$ of later $d$'s. Call a pair consisting of a $c$ before a $b$ an inversion. Let $X_{ij}$ count inversions with $P=i$ and $Q=j$. Given the first two lines of (1), the last three lines are equivalent to

$$
\sum 1=2(u+1)^2,\qquad
\sum P=\sum Q=2(u+1)(u+2),\qquad
\sum PQ=2(u+2)^2,
\tag{2}
$$

where each sum runs over inversions. Over all $b,c$ pairs each sum is $N^2$, since the label totals are $[ab]=[cd]=N$. The forward pairs give $[bc],[abc],[bcd],[abcd]$, respectively.

In $W$ the first two lines of (1) are immediate. The nonzero inversion counts are

$$
X_{11}=2u^2,\qquad X_{12}=X_{21}=2u,\qquad X_{22}=2.
$$

They give (2). Reverse the word and interchange $a,d$ and $b,c$. This operation exchanges the two labels on inversion pairs and exchanges the two label totals. It takes $W$ to $V$ and preserves (1).

## The four markers

Consider any word satisfying (1). First, **no prefix has exactly $N-1$ occurrences of $ab$**. Otherwise write the word as $LR$ with $[ab]_L=N-1$. Then

$$
1=[a]_L[b]_R+[ab]_R.
$$

Both $[a]_L$ and $[b]_R$ are positive, so both are one. Now $[b]_L=N-1=[ab]_L$. Every $b$ in $L$ follows its sole $a$, and the remaining $b$ follows it too. Every $bc$ extends to an $abc$ using this $a$, contradicting $[abc]<[bc]$.

Suppose the first $d$ comes before the first $a$. Write the word as $S\,d\,T\,d\,U$ and put $Y=S\,d\,T$. Only the second $d$ can end an $abcd$. Consequently

$$
[abc]_Y=[abcd]=N^2-2(u+2)^2>N^2/2.
$$

As $[abc]_Y\le N[ab]_Y$, we have $[ab]_Y>N/2$. The increase in the number of $abc$'s after $Y$ is $[abc]-[abcd]=N-1$. Each new $c$ contributes at least $[ab]_Y$, so there is exactly one new $c$. Its preceding prefix has $N-1$ occurrences of $ab$, which is impossible.

The first $a$ therefore precedes the first $d$. Apply the same argument after reversal and letter interchange. The last $a$ precedes the last $d$.

It follows that an inversion with $P=0$ must have $Q=2$, and an inversion with $Q=0$ must have $P=2$. Write $Z=X_{02}$ and $Y'=X_{20}$. Now $\sum(2-P)(2-Q)$ counts exactly $X_{11}$. By (2) it equals $2u^2$. In particular a $c$ after the first $d$ precedes a $b$ before the second $a$. The four markers occur in the order $adad$.

## Forcing the middle block

Split the word at its markers as

$$
L\,a\,R\,d\,M\,a\,T\,d\,U,
$$

where the five blocks use only $b,c$. Set $A=[b]_L$ and $H=[c]_U$. The $N$ labels $P$ have total $N$, so as many are two as zero. The same holds for $Q$. Hence

$$
[b]_T+[b]_U=A,\qquad [c]_L+[c]_R=H.
$$

All $H$ letters with $Q=2$ precede all $A$ letters with $P=2$, so $X_{22}=AH$. Substituting $X_{11}=2u^2$ into (2) gives

$$
X_{12}=2u-2Z,\quad X_{21}=2u-2Y',\quad AH=2+Z+Y'.
\tag{3}
$$

For instance, $\sum(2-P)$ equals $X_{11}+X_{12}+2Z$. Both $A,H$ are positive.

If $Z>0$, a $c$ before the first $a$ precedes every $b$ with $P=1$, so $2u-2Z\ge N-2A$. This forces $A\ge Z+3$. Likewise $Y'>0$ forces $H\ge Y'+3$. Either positive value contradicts (3), since

$$
AH\ \ge\ A+H-1
$$

and the bounds on the two positive integers would give $A+H-1>2+Z+Y'$. Thus $Z=Y'=0$ and $(A,H)$ is $(1,2)$ or $(2,1)$.

Put $x=[b]_M$ and $y=[c]_M$. All inversions counted by $X_{11}$ lie entirely in $M$. Each of its $x$ letters $b$ follows all $H$ letters with $Q=2$, and each of its $y$ letters $c$ precedes all $A$ letters with $P=2$. Therefore

$$
2u^2=X_{11}\le xy,\qquad Hx\le X_{12}=2u,\qquad Ay\le X_{21}=2u.
$$

Since $AH=2$, we have $x\le uA$ and $y\le uH$. Their product can reach $2u^2$ only with equality throughout. In particular

$$
M=c^{uH}b^{uA}.
$$

## Recovering the other blocks

There are $N-(u+2)A$ letters $b$ in $R$ and $N-(u+2)H$ letters $c$ in $T$. Both counts are positive, since $N-2(u+2)=1$.

All $X_{12}$ inversions have already been used by the $b$'s of $M$. Thus every $b$ in $R$ must come before every $c$ in $L$ or $R$. This leaves no $c$ in $L$ and forces $R$ to end with all $H$ of those $c$'s. Similarly all $X_{21}$ inversions have been used by the $c$'s of $M$. Every $c$ in $T$ must follow all $b$'s in $T$ or $U$. Thus $U$ has no $b$, and $T$ starts with all $A$ of those $b$'s.

The word is forced to be

$$
b^A\,a\,b^{N-(u+2)A}c^H\,d\,c^{uH}b^{uA}\,a\,
b^A c^{N-(u+2)H}\,d\,c^H.
$$

The two choices of $(A,H)$ give $W,V$, proving the class claim.

## Computing the minimum

Both words have length $2N+4=4u+14$. In the first half they agree exactly at positions $1,4,u+6$, numbered from one. Indeed their first four letters are $babb$ and $bbab$. The next $u+2$ letters in $V$ are $c\,d\,c^u$, facing $b^{u+1}c$ in $W$. Of these, only the last pair agrees. Up to the midpoint the remaining letters in $V$ are $b$'s, while $W$ has only $c$'s and $d$'s. Reversal with letter interchange reflects the agreements across the midpoint.

There are precisely six agreements in the whole word. Since the class has just these two members, its minimum Hamming distance is $4u+8$. This tends to infinity even with the alphabet fixed, answering [Question 5.2](https://arxiv.org/pdf/2410.15004v1#page=14).

## Check on finite examples

The [example checker](verify.py) recovers a class from its ten counts by trying every possible final letter. Deleting that letter $x$ subtracts $[q]$ from $[qx]$ for every tracked pattern ending in $x$. No nonempty such $q$ ends in $x$, so its count is unchanged. Each step removes one singleton occurrence. The all-zero state represents the empty word. Negative counts are impossible, and $[rs]\le[r][s]$ holds at every split because a scattered occurrence determines its two constituent occurrences. These tests discard no valid prefix. The recursion covers all possible words without relying on the marker argument.
