# Six leaves on a theta graph

Take the paths $0$–$1$, $0$–$2$–$1$ and $0$–$3$–$4$–$5$–$1$. Attach leaves $6,7$ to $0$, leaves $8,9$ to $1$ and leaves $10,11$ to $3$. The resulting simple connected graph $G$ has 12 vertices and 13 edges. Its 2-core is $\Theta(1,2,4)$, since deleting the six leaves leaves every remaining vertex with at least two neighbors.

We prove
$$
\dim G=3,\qquad \operatorname{edim} G=5.
$$
This answers [Mostafa's further question in §5](https://arxiv.org/pdf/2612.31371v1#page=8) in the negative. In particular, the two dimensions can attain opposite ends of the third interval in Theorem 5.1 on the *same* graph.

## Lower bounds

Every landmark outside a pair of sibling leaves is equidistant from them. It is also equidistant from the two edges to their parent. Consequently a generator of either kind must meet all three sibling pairs. This proves the vertex lower bound.

For the edge lower bound, inspect the four edges $1x$ with $x\in\{2,5,8,9\}$. Each landmark $w$ reports
$$
d(w,1x)=\min\{d(w,1),d(w,x)\}
=d(w,1)-\mathbf{1}_{D_x}(w),
\qquad D_x=\{w:d(w,x)<d(w,1)\}.
$$
The last identity uses adjacency of $1$ and $x$. The four sets are

| $x$ | $D_x$ |
| --- | --- |
| $2$ | $\{2\}$ |
| $5$ | $\{4,5\}$ |
| $8$ | $\{8\}$ |
| $9$ | $\{9\}$ |

For $2$ the only other neighbor is $0$, which is adjacent to $1$. For $5$ the core distances in order $0,1,\ldots,5$ are $(2,1,2,2,1,0)$, compared to $(1,0,1,2,2,1)$ for $1$. Each leaf adds one to both distances from its parent. The last two rows follow directly from the leaf property.

If landmarks miss two of the sets, the corresponding edges both report the distance vector of $1$. Hence at least three of these four disjoint sets must be hit. None contain any member of $\{6,7\}$ or $\{10,11\}$. Those two sibling pairs require two more landmarks, giving five in all.

## Upper bounds

Use the ordered landmarks $(6,8,10)$ for vertices and $(2,4,6,8,10)$ for edges. Each digit in the table is one coordinate. The entries within each vector column are distinct.

| Vertex | Vertex vector | Edge | Edge vector |
| ---: | :---: | :---: | :---: |
| 0 | 122 | 0–1 | 12112 |
| 1 | 213 | 0–2 | 02122 |
| 2 | 223 | 2–1 | 02213 |
| 3 | 231 | 0–3 | 11121 |
| 4 | 332 | 3–4 | 20231 |
| 5 | 323 | 4–5 | 20322 |
| 6 | 033 | 5–1 | 11213 |
| 7 | 233 | 0–6 | 12022 |
| 8 | 304 | 0–7 | 12122 |
| 9 | 324 | 1–8 | 12203 |
| 10 | 340 | 1–9 | 12213 |
| 11 | 342 | 3–10 | 21230 |
| | | 3–11 | 21231 |

Thus both lower bounds are sharp. The proof uses only distances in this graph.
