# A short representative of every allowed excess

Use the notation of the [full count](ALL.md) for paths of order eight. A block is a ready saturated graph. Its parameters here are order and excess, written as \((m,D)\) with \(D=718e-1025m\). Parameters add under disjoint union by the [readiness argument](CUTOFF.md).

**Claim.** For \(0\le a<718\), if \(a\ge c_{a\bmod5}\), then there is a block of order at most 874 and excess \(a\).

The [finite blocks](PROOF.md) of orders 21, 28 and 35 have excesses 15, 20 and 25. Thus
\[
 I(t)=(7t,5t)
\]
is available for every integer \(t\ge3\). Reduce \(t\) by threes to \(3,4\) or \(5\). Write \(S(m,d;t)\) for a block with parameters \((m+7t,d+5t)\) when all three cases \(t=0,1,2\) are supplied. For every \(t\ge3\) add \(I(t)\) to the first case. The five original triples are the [star blocks](STARS.md). Two more triples and the block of order 139 come from the [small constructions](SHARP.md). The orders 36 and 38 occur in the finite blocks.

Put \(r=a\bmod 5\), \(j=(a-c_r)/5\). Choose as follows. A plus sign denotes disjoint union.

| \(r\) | Range of \(j\) | Choice | Largest order used |
|---:|---:|---|---:|
| 0 | 0–2 | \(S(718,0;j)\) | 732 |
| 0 | 3–124 | \(I(j)\) | 868 |
| 0 | 125–143 | \((38,540)+I(j-108)\) | 283 |
| 1 | 0–77 | \(S(334,136;j)\) | 873 |
| 1 | 78–116 | \((36,436)+I(j-60)\) | 428 |
| 2 | 0–33 | \(S(640,252;j)\) | 871 |
| 2 | 34–93 | \((139,407)+I(j-31)\) | 573 |
| 3 | 0–29 | \(S(666,168;j)\) | 869 |
| 3 | 30–109 | \(S(158,318;j-30)\) | 711 |
| 4 | 0–26 | \(S(692,84;j)\) | 874 |
| 4 | 27–126 | \(S(163,219;j-27)\) | 856 |

All displayed \(I\) arguments are at least three. Each excess is \(c_r+5j\), and the ranges cover all 592 allowed values. For example, \(a=567\) has \(r=2,j=63\), giving order \(139+7\cdot32=363\) and size \(199+10\cdot32=519\).

If \(a=718\lceil1025n/718\rceil-1025n\), such a block has order \(m\equiv n\bmod718\), since \(207\cdot718-145\cdot1025=1\). For \(n\ge157\) we have \(m\le874<n+718\), so \(m\le n\). Adjoin copies of the zero-excess block of order 718 to attain the lower bound at \(n\).

## A shorter lower-bound calculation

The following arithmetic also follows from the [full count](ALL.md), but uses only a subadditive function of 15 residues in place of the enumeration. Assume the incidence hypotheses and equations (1)–(6) of [the full count](ALL.md), including the variable ranges and \(S=0\Rightarrow D_s=0\). Only \(D\le247\) is needed for the application. The arithmetic below works under these hypotheses for \(D<252\). Put \(z=d+2h-u\), which is nonnegative by (3). The \(h,d,u\) terms in \(12D\) become \(2080h+446d+252z\). Since \(d,D_p,D_s\) have the same parity, an odd value would force \(S\ge1\) as well, costing at least
\[
 446+1218+520+1008=3192>12\cdot251.
\]
Hence write \(d=2f,\ D_p=2X,\ D_s=2Y\). If \(S=0\) then \(Y=0\), and if \(S>0\) then \(D_s\ge4\) would cost at least \(1008+4\cdot520>12\cdot251\). Thus \(Y\le S\). Divide (6) by four to get
\[
\begin{aligned}
3D={}&15v+431b+(446T+63q)+(520h+223f+63z)\\
 &+672K+(252S+52P+260Y)+286F+609X.
\end{aligned}
\]
Define \(L\) on residues zero through fourteen in order by
\[
 (0,286,512,408,304,590,756,712,608,504,475,356,252,223,509).
\]
The finite checks are \(L(i+j)\le L(i)+L(j)\) with arguments modulo 15, and \(L(x)\le x\) for each of the charges
\[
\begin{array}{rl}
 &15,\ 431,\ 672,\ 286,\ 609,\\
 &446+63i\quad(0\le i\le1),\\
 &520+63i,\ 223+63i\quad(0\le i\le2),\\
 &252+52j+260i\quad(0\le j\le3,\ 0\le i\le1).
\end{array}
\]
All indices are integers. To split the three parentheses into these charges, distribute \(q\le T\) units over \(T\) sites with capacity one, then \(z\le2h+2f\) over \(h+f\) sites with capacity two. Distribute \(P\le3S\) and \(Y\le S\) independently over \(S\) sites of capacities three and one. Thus \(3D\ge L(3D\bmod 15)=3c_{D\bmod5}\). The same conclusion holds immediately when \(D\ge252\).

Run `python3 -IBO short_orders.py` for the [progressions, finite price checks and exceptional budget](short_orders.py). The incidence classification used to obtain (1)–(6) and the block verification are separate arguments.
