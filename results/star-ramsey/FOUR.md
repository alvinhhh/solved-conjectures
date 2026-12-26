# Three two-leaf stars at auxiliary thresholds five and six

On $q$ disjoint four-cycles and an additional isolated vertex, add three edge-disjoint matchings from the complement. **For $q\le5$, the union has an independent set of order $q+1$.** We prove this by a structural reduction and a finite enumeration with the [standalone checker](four_check.py). The [argument for $q\le3$](ODD.md#the-two-small-values-with-all-capacities-one) does not need this enumeration.

In the notation of the [general formula](ODD.md), take $k=4$, $h=S=3$, $q=b-1$. The independent set gives a complete auxiliary graph of the required order, so deleting the four-cycles still forces a target. The upper bound on deletions gives equality. For $b=5$ the order is 17 and the restricted size is $136-16=120$. For $b=6$ the order is 21 and the restricted size is $210-20=190$. Both results hold for every auxiliary family of the specified threshold.

## The auxiliary class

Every graph in the following hereditary class on at most twenty vertices satisfies $4\alpha\ge n$. At any order the four-cliques of a minimum obstruction are pairwise disjoint, as proved in [the final reduction](#disjoint-four-cliques). We leave $q\ge6$ unresolved.

Work in the hereditary class of simple graphs whose edges partition into F and three matchings, where each component of F is a four-cycle or a path on one to four vertices. No old block labels are required. If the question fails, taking the distinguished isolate of the cycle factor and deleting its closed neighborhood removes at most four vertices. This leaves a graph with at least 4(q−1)+1 vertices and independence number at most q−1. Conversely, any graph in the hereditary class violating 4α≥n gives an obstruction for some q. Take a minimum one of order 4t+1, fit each F-component into its own four-cycle, and fill out any unused places with fresh vertices, adding one fresh isolate of F. Remove from the old matchings any edge supplied by a newly completed cycle. With q cycles this adds 4(q−t) new vertices. Group the new vertices into four-cliques by using the three perfect matchings on each group, omitting edges already in the cycle factor. The new graph has independence number at most t+(q−t)=q. Extra cycles can be added in groups of four vertices the same way.

Minimize first order and then edge count among graphs with n>4α. Put t=α(G). Deleting a vertex shows n=4t+1. The graph is connected by applying minimality to components. Every edge is α-critical, meaning that deleting it increases α. No five vertices support a K5, since three matchings supply at most six of its ten edges, and four F-edges on five vertices require a four-cycle plus an isolate, leaving that isolate with insufficient degree. The independent-set bound below gives minimum degree four and the decomposition gives maximum degree five.

Each path component loses two degree incidences relative to a cycle. Each matching misses at least one vertex since n is odd. Thus there are at least 2p+3 vertices of degree four if F contains p paths. Every path has order two through four by the minimum degree, and their orders sum to one modulo four. In particular p≥2, so G has at least seven vertices of degree four. In all that follows the common-triangle reduction means the [exclusion of a five-clique minus an edge](#common-triangle-reduction). The finite checks safely retain some graphs already excluded by this stronger reduction.

## Overlap forest

For every nonempty independent I, |N[I]| ≥ 4|I|+1, by applying minimality outside N[I]. Let B be the bipartite graph of incidences between I and the open neighborhood of I. Write c for its number of connected components and h for the number of degree-five vertices of G in I. Its cycle rank is

    |E(B)| − |V(B)| + c = 4|I| + h − |N[I]| + c.

Applying the neighborhood bound separately in each component shows this is at most h. In particular every independent set of degree-four vertices induces a forest of incidences. In each connected incidence tree of such vertices, deleting its entire closed neighborhood leaves a graph of order 4(t−|I|) and independence number exactly t−|I|. Any degree-four vertex outside with one neighbor in the deleted neighborhood, or degree-five vertex with two, extends this tight deletion. Larger intersections are impossible.

In particular for nonadjacent vertices x,y the number of common neighbors is at most d(x)+d(y)−7, by taking I={x,y}. We will call degree-four vertices low and degree-five vertices high.

**There is a high vertex.** First G has no cut vertex z. If it did, for each component D of G−z choose an edge from z to a different component. Deleting this edge gives an independent set of order t+1 containing both endpoints. Discarding z leaves a maximum independent set of G−z, since α(G)=t. Its restriction to D is maximum there and avoids the neighbors of z. Combining these separately chosen restrictions over all components gives t vertices to which z can be added, a contradiction.

Suppose now that G is 4-regular. There are two nonadjacent vertices x,y with a common neighbor, since G is connected and has no K5. Among such pairs maximize the order of a largest component L of G−{x,y}. Every component meets both neighborhoods, by the absence of a cut vertex. If a second component D contains a vertex missing x, it has adjacent vertices a,b with a adjacent to x and b missing x. Now x,b have a common neighbor a and G−{x,b} contains the connected set L∪{y}, a contradiction. Thus D is complete to x, and similarly to y. The common-neighbor bound gives |D|≤1, contrary to minimum degree four. Hence G−{x,y} is connected. Give x,y the same color, root a spanning tree of the remainder at a common neighbor and color the remaining vertices from leaves toward the root with four colors. Every nonroot has an uncolored parent, and the root sees a repeated color. A color class has size at least t+1, a contradiction.

## Common triangle reduction

No triangle has two nonadjacent common neighbors.

Suppose a triangle T={a,b,c} has two nonadjacent common neighbors x,y. Write R for the graph on the other 4t−4 vertices. Since |N[x]∪N[y]|≥9, each tip has degree five and their four outside neighbors are distinct. We have t−1≤α(R)≤t by minimality. If α(R)=t−1 then T has no outside edge. Deleting such an edge cannot raise α since a set using the triangle vertex cannot use either tip. If α(R)=t, each member of T has one outside neighbor, forced in every maximum set of R, and all five named vertices have degree five.

In each case delete T and identify x,y as v, retaining the four outside edges of the tips. When α(R)=t we will also add an edge between two distinct forced vertices in R. They were nonadjacent because they occurred together in an independent set. The resulting graph has 4(t−1)+1 vertices and independence number at most t−1. Indeed a set containing v lifts by replacing v with both tips. A set avoiding v has size at most t−1 by the condition on R and, if needed, the new edge. It remains to check the decomposition.

On the five named vertices there are nine edges. Each matching contributes at most two, so F contributes at least three. Each triangle vertex needs an internal F-edge since it has four internal neighbors. There are only three shapes.

1. A four-cycle and an uncovered tip y. Label the cycle so its two missing diagonals are ac and bx. Keep y's outside F-edges and transfer x's two outside matching edges to v with their colors. If an extra edge is needed, give ac color 1 and ya,yc colors 2,3 in that order. Then yb has color 1. The outside edges of a,c have colors 3,2 and the outside edge of b has one of those colors. The two same-color outside edges have distinct outside endpoints. Join those endpoints in the freed color.

2. A path on four vertices and an uncovered tip y. This path is a whole F-component. Its ends cannot have degree five in G. Thus α(R)=t−1 and x is internal to the path. Keep y's outside F-edges and transfer x's two outside matching edges as before.

3. A three-vertex path and a separate edge. If both tips were on the path, they would be its ends and, since both have F-degree two, the path would have to close through a common outside neighbor, impossible. So orient the names with x on the path and cy the separate edge. Both a,b are on the path.

   * For the path a−x−b, c uses all three matching colors on a,b,x. Consequently ab has the color of cx, and ya,yb use the other two colors. Keep y's one outside F-edge and one outside matching edge (of color cx), and transfer x's two outside matching edges into the free colors. If α(R)=t then the path closes as a four-cycle through a vertex w, the common outside neighbor of a,b. The outside F-neighbor z of c is distinct from w. After deleting T and x, w is an F-isolate, and z is isolated or at the free end of the path left from the component containing cy. Join w to z by F. More explicitly, if that component was a cycle, the resulting path is v−y'−z−w, where y' was the outside F-neighbor of y. If it was a path, wz is a separate edge.
   * For the path x−a−b, the end x must extend to an outside vertex w. If α(R)=t, b also has F-degree two and the path closes through w. If α(R)=t−1, b has no outside edge and the component is the four-vertex path w−x−a−b. The coloring works in both cases. Name the colors on ca,cb,cx as 1,2,3. Then bx has color 1, by has color 3 and ay has color 2. The remaining outside matching edges at x,y have colors 2,1 respectively. Combine these at v. Retain both outside F-edges, to w at x and to y' at y.

     In the case α(R)=t, w is the forced neighbor of b and z, the outside F-neighbor of c, is also forced. They are distinct. The component through cy is either z−c−y−y' or that path closed by y'z. Add wz to F. The new component is either the path z−w−v−y' or that path closed by y'z.

     In the case α(R)=t−1, no extra edge is needed. Here b has no outside edge and can only be the end of w−x−a−b, while c has no outside edge and the component through cy is c−y−y', possibly extended once beyond y'. The new path through w−v−y' has order at most four.

The disjoint outside tip neighborhoods prevent conflicts among transferred edges. Any extra matching edge uses the common color released at its two endpoints. All components remain allowed. This contradicts minimality.

## Maximum independent set identity

Fix a maximum independent set S with as many degree-four vertices as possible. Write B_i for i together with its private neighbors for i in S. Each B_i is a clique, and if it contains any degree-four vertex then i has degree four, by single-vertex exchange. Write k(x)=|N(x)∩S| outside S. Counting S-to-outside incidences gives

    sum_i (|B_i|−2−[d(i)=4]) = 2 + sum_{k(x)≥3} (k(x)−2).

For a proper subset J of S the union of B_i over J, together with all multiple neighbors supported entirely on J, has size at most 4|J|, by deleting the closed neighborhood of S minus J. In particular two private four-cliques share no double neighbor when t≥3.

## Clique deletion

For a four-clique C, every maximum independent set of G−C has size t and hits every one of the four lists L_c=N(c) minus C. A singleton list therefore forces its vertex in all of them. Moreover, if L_c={u}, and u belongs to another list L_d, then L_d={u} as well. Otherwise deleting d's edge to a second list member would not raise independence. The same observation applies to any forced vertex. Two distinct singleton list values can never be joined by an admissible matching edge after C is deleted, since the resulting smaller graph would still be bad. In particular their lost colors cannot agree, and if their lost colors differ they must be connected by an alternating path of those colors in G−C. Otherwise interchanging the colors on one component frees a common color.

## Boundary vertex for order thirteen

If t=3, G has e=29−z edges, z≥0, and exactly 7+2z vertices of degree four. There is a degree-four vertex v having b≥1 degree-five neighbors and m edges in its neighborhood with m−b≤2.

Indeed each component of the degree-four subgraph has a vertex with a degree-five neighbor by connectivity and the existence of a high vertex. If every such vertex violates the desired bound, then each has b=1 and m=4. Here m≥5 is impossible by the common-triangle reduction above, since v has degree four. A cycle in its neighborhood would put nonadjacent degree-four vertices opposite each other with at least two common neighbors. Thus the neighborhood is a triangle with a pendant edge. The pendant vertex must have degree five by the same pair bound, so v lies in an all-degree-four clique C.

The four singleton lists outside C force all their values into every maximum independent set of G−C. If there are at least three distinct values then exactly three are possible, forming the unique independent triple of G−C. All six remaining vertices must each see at least two of that triple, by single exchanges. Adding four edges back to C requires degree sum at least 16 on the triple, impossible. Consequently there are at most two values. No value is repeated three times by the common-triangle reduction, and any repeated value must have degree five by the pair bound. Therefore C is an entire degree-four component. This would make the number of degree-four vertices divisible by four, a contradiction.

For the chosen v, H=G−N[v] has eight vertices and α(H)=2. Its triangle-free complement J has

    e(J) = 28 − (29−z − 16 − b + m) = 15 + z + b − m ≥ 13.

Its maximum degree is at most four since H is K5-free. A bipartite J therefore has parts of size four (each is a clique in H). If J is not bipartite, its shortest odd cycle has length five or seven. A seven-cycle with one remaining vertex gives at most ten edges. A five-cycle with three remaining vertices gives at most 5+6+2=13 edges, so equality is necessary and the three vertices induce a path, each having two neighbors on the five-cycle.

## Completing q = 4

This proof uses the common-triangle reduction above and a small finite split for order thirteen. If there is an obstruction on seventeen vertices with the distinguished isolate in the cycle factor, deleting its closed neighborhood as above gives a minimum obstruction of order at most thirteen. Its order is therefore 5, 9 or 13. The parity argument above gives e(G)≤(5|G|−7)/2. Connectivity follows by applying minimality to separate components.

Order five would be K5. At order nine the complement J is triangle-free with at least 17 edges, minimum degree at least three, maximum degree at most four, and independence number at most four. It is nonbipartite by the last condition. A shortest odd cycle is induced, so lengths seven and nine would yield at most 7+6+1 edges. For a five-cycle the remaining four vertices supply at most four edges among themselves and eight to the cycle. Equality is necessary. Thus those four vertices form a four-cycle, each attached to an independent pair of the five-cycle. Adjacent vertices of the four-cycle have disjoint attachment pairs. If both opposite pairs of vertices have identical attachments within each pair, one five-cycle vertex has degree two in J. Otherwise two opposite vertices have distinct attachment pairs, which must then intersect in one vertex x, since a common disjoint pair is available. Their two common neighbors on the four-cycle have the same attachment pair, the two cycle vertices outside this union. These two vertices of the five-cycle are the neighbors of x on that cycle. Consequently x and the two common neighbors have identical open neighborhoods of size four in J. They form a degree-four triangle in G complete to the two other five-cycle vertices outside their open neighborhood and distinct from x. Those two vertices are adjacent in J, contradicting the common-triangle reduction.

At order thirteen, use the boundary vertex proved above. The [checker](four_check.py) implements the following finite calculation, with no external packages.

1. For J bipartite take all ways to omit zero through three edges from K4,4, skipping only row and column permutations and transpose. For a nonbipartite J, fix the middle vertex of the three-vertex path to attach at 0,2 around the five-cycle. Both path ends attach at either 1,3 or 1,4, and reflection interchanges those options. Hence only equal versus different pairs matter.
2. Label the four neighbors Q of v with the b high-degree neighbors first. Enumerate graphs with m edges on Q up to permutations preserving the degree labels. The bounds b−1≤m≤min(4,b+2) come from the upper bound 16 on e(J), the common-triangle reduction, and the choice of v. For nonadjacent vertices i,j use |N(i)∩N(j)|≤d(i)+d(j)−7.
3. Enumerate each row R_i of edges from i in Q to H. Its size is d(i)−1−d_Q(i). Its complement must contain an edge of J by criticality of vi. For nonadjacent i,j the complement of their row union cannot contain a J-edge, since that would give an independent four-set. Enforce final column degree capacities and the common-neighbor bound after counting full assignments. The preliminary count includes 319 assignments that exceed a column capacity and are rejected. Identical-degree adjacent true twins inside Q can be ordered by their rows. Check every pair of resulting vertices. A pair has an independent pair among its common nonneighbors if and only if it is an edge, by α=3 and criticality. Also check the degree bounds, common-triangle reduction and absence of K5.
4. For each isomorphism class enumerate every partition into cycles of order four or paths of order two through four. Path endpoints have degree four. There can be at most 13+3·6−e(G) paths by the matching sizes. Remove the chosen edges and try every proper coloring of remaining edges with three colors, branching first on an edge with fewest available colors.

The ten choices of J give 3,705 complete row assignments after the early restrictions, 234 survivors, four isomorphism classes, and 200 candidate cycle/path factors in those representatives. None admits the remaining three matching colors. The printed adjacency masks use bit j for vertex j, starting at zero. The verifier only tests the broader hereditary class, so a negative answer also excludes graphs that must retain the original cycle labels.

This establishes α≥5 for q=4. The order-seventeen case below extends this result by one further cycle.

## Four-cliques with paired attachments at any order

Suppose C is a clique of four degree-four vertices and its external edges go twice to u and twice to v. Both u and v are in every maximum independent set of G−C. They are nonadjacent and have degree five, since either one has two common neighbors with a nonneighbor in C. If (G−C)+uv admits a decomposition in the hereditary class, its independence number is at most t−1 on 4(t−1)+1 vertices, a contradiction.

The joining step need not preserve old block labels.

If the matching colors lost at u and v overlap, add uv with a common color. Otherwise all r matching edges from C to the two vertices have distinct colors. Each such color misses at least one vertex of C by parity. Thus the sum of F-degrees in C is at least 4+r. Exactly 4−r incidences are external, so F[C] has at least r edges.

This forces r≤2. Four matching edges would need too many distinct colors. For r=3, three internal edges require a spanning path or a cycle, neither allowing the fourth crossing incidence. If both u,v have two F-edges into C, both become F-isolates, and we can join them. If one has two F-edges into C and the other has one, the former becomes an isolate and the latter is left on a path of order at most three. Indeed an F-cycle through the latter and C would have to cross by the other terminal as well, requiring either adjacent terminals or a vertex of C with two outside edges. Join the isolate to the exposed end of the path.

If r=2 with both F-crossings going to one terminal, the four vertices of C and that terminal are all nonisolated in their induced F and span at least four edges. No union of allowed components on five vertices has this property. Finally, if each terminal has one F-crossing, each has one retained F-edge by degree five. Neither crossing lies in a cycle as above. They lie in distinct paths, since joining them inside C with both retained edges would take at least six vertices, and joining them outside C would take at least five. Each path uses at most two vertices of C. If one uses only one, the other must use all three remaining vertices or F[C] has fewer than two edges (all vertices of C require positive F-degree). Hence each uses two and after deletion leaves a two-vertex path. Joining these paths gives an allowed path of order four. This excludes the configuration.

## Additional bound at order seventeen

At t=4, no four-clique C of degree-four vertices can survive. As before the outside values of its four singleton lists are forced in every maximum independent set of G−C, and repetition three times is impossible. Two values are excluded by the joining argument. Four would leave a unique maximum set of four among thirteen vertices, requiring degree sum at least 2·9+4>20. For three values write A for the forced triple. The vertices in G−C−A missing A form a nonempty clique D of order h≤4. The other 10−h vertices all hit A, and any vertex hitting it just once must be complete to D, or it could replace its unique neighbor in A in a maximum set. If h=1 the maximum set is unique, already impossible. For h=2 at most four vertices hit A once by the degree capacities of D. For h=3 at most three do. For h=4 none do since K5 is forbidden. Consequently the sum of degrees in A is at least 4+2(10−h) minus respectively 4, 3, or 0. For h=2 or 4 that exceeds 15. For h=3 equality would force three outside vertices complete to D, all degree five by the common-triangle reduction. They are pairwise nonadjacent by K5 exclusion, so the three together with their three common neighbors have closed neighborhood of size at most 12, contrary to the independent-triple bound. Thus this last case is impossible as well.

In particular the boundary-vertex argument applies to order seventeen, giving a vertex v of degree four with b≥1 and m−b≤2. Its antineighborhood has twelve vertices, independence number three, degrees from three to five, and at most 25 edges.

## Completing q = 5

We now give the finite enumeration for order seventeen. Run both enumerations from this directory using just the Python standard library.

```sh
python3 -IB four_check.py
```

### The antineighborhood

Choose v minimizing s=m−b among vertices of degree four with b>0. Write Q=N(v), H=G−N[v], and e=e(H). Then e(G)=e+16+b−m≤39. Since s≤2, e≤25. By minimality and extension by v, H has order twelve and independence number three. Every subgraph of G of smaller order satisfies 4α≥n. Thus in any spanning subgraph X of H with independence number three we have |N_X[I]|≥4|I| for independent I, by applying this inequality to the remainder. In particular X has minimum degree at least three and at least eighteen edges.

Delete edges in H until a spanning graph X critical for independence three remains. In any critical graph no closed neighborhood is properly contained in another. Indeed if N[u] is properly contained in N[w], choose z in their difference on w's side. A larger independent set after deleting wz uses both w,z. Replacing w by u contradicts maximality of the original independence number.

The core enumeration enumerates X as follows.

* If X is disconnected, each component has size four times its independence number by the subgraph inequality and summation. Thus there is an isolated K4. The other eight vertices have independence number two, so their complement is triangle-free. Generate all such complements of maximum degree at most four. This degree bound follows because each neighborhood is an independent set in the complement and X is K5-free. Test criticality and the degree and edge bounds.
* Otherwise choose a vertex x of minimum degree d=3 or 4. Its antineighborhood T has 11−d vertices and independence number two. Generate triangle-free complements J of T as above. The recursion for triangle-free graphs adds a last vertex of minimum degree with an independent neighborhood, considers every such subset, and discards repeats only by actual isomorphisms. Conversely removal of a minimum-degree vertex shows completeness.
* Enumerate the graph on the d neighbors of x and their degrees in X. They cannot form a clique by the closed-neighborhood observation and connectivity. Any neighbor adjacent to all the others must have degree d. A nonadjacent pair i,j has at most d_X(i)+d_X(j)−6 common neighbors since its closed neighborhood has size at least eight. If d=4 at most two vertices have degree five, by the edge bound.
* Attach rows from these neighbors to T exactly as for order thirteen. A row misses a J-edge by criticality of its edge to x, while two nonadjacent rows together meet every J-edge. Enforce column degrees between d and five, and order adjacent interchangeable rows. Test independence and criticality by the common-nonneighbor pair criterion used above. This generates five disconnected possibilities, 54 further graphs for d=3 and ten more for d=4, up to isomorphism.
* The extension step starts with these 69 graphs. It adds every possible edge respecting the maximum degree and K5 exclusion up to 25 edges. It suffices to try one vertex per class of equal closed neighborhoods, since any two such vertices can be interchanged. Isomorphism removal uses a vertex invariant only to prune the search for an adjacency-preserving bijection. This gives 2,320 possibilities for H. For e=18 through 25 the counts are respectively 1, 1, 4, 14, 53, 172, 552 and 1,523.

### Attaching Q and v

The attachment step takes each H, all b from one through four, and 0≤m≤min(4,b+2). There must be at least b vertices of degree five among the 2(e(G)−34) such vertices. Enumerate Q up to permutations preserving the degree labels. Reject a high vertex adjacent to the other three members of Q by the closed-neighborhood observation. Also reject an all-low triangle in Q by the order-seventeen four-clique reduction.

For each i in Q write R_i for its set of neighbors in H. These rows have sizes 3+[i is high]−d_Q(i). The following rules are necessary.

* Each row misses an independent triple of H by criticality of vi. Two nonadjacent rows together meet every independent triple. Three pairwise nonadjacent rows together meet every independent pair. Four pairwise nonadjacent rows cover H. Hence the row-size sums for independent pairs and triples are at least four and eight respectively, using 4α≥n in the uncovered part of H.
* For nonadjacent i,j use the common-neighbor bound in G. If i has only one nonneighbor j within Q, the rows R_i,R_j are disjoint. Otherwise deleting an edge from i to their common row vertex could not give an independent five-set. Such a set would use i, could not use v, and would need another member of Q since H has independence number three. Its only choice j conflicts with the common row vertex.
* Column multiplicities are between max(0,4−d_H(x)) and 5−d_H(x). The program sorts the columns within each class of equal closed neighborhoods in H by their entries in row selection order. When no such symmetry is used it may sort interchangeable adjacent rows instead. It encodes a family of subsets of H as a 4096-bit integer, where bit r denotes the subset whose own 12-bit mask is r. For an upward-closed family B, `expand(B,R)` represents the sets U with U∪R in B. For each i in R it keeps every set and also allows removing i from any set containing it. This implements the joint hitting conditions.
* Check the boundary minimum s at all other degree-four vertices having a high neighbor. Check the pair bound, exclusions of K5, low common triangles and all-low four-cliques, and every edge's criticality by finding an independent triple among the common nonneighbors. For every final representative a second direct check loops over all five-subsets and verifies that none is independent and every edge is the sole edge of some five-subset.

The run gives 21,447 complete assignments, of which 149 pass the criticality and structural checks, yielding 30 isomorphism classes. Test the cycle/path partitions and matching colors as at order thirteen. None of the 583 candidate partitions works. The checker enforces these counts even with Python optimization enabled. This is an elementary computer-assisted proof, with no external solver or formal proof assistant.

It follows that every graph in the hereditary class on at most twenty vertices satisfies 4α≥n. For the original question this proves q=4 and q=5, and a failure at any larger q requires a minimum obstruction of order 4t+1 with 5≤t≤q−1.

## Restrictions for the remaining orders

The [last reduction](#disjoint-four-cliques) shows that all four-cliques are pairwise disjoint. Among the 30 order-seventeen representatives, 24 already violate this restriction. Six pass this test but fail the factor and matching check. No overlap restriction was used to generate the candidates.

A four-clique C consisting entirely of degree-four vertices is possible in a minimum obstruction only with **at least five path components in F and at least thirteen degree-four vertices in G**. Here is a stronger form of the paired-attachments argument.

Every outside endpoint of an edge of C is forced in every maximum independent set of G−C. If any two distinct such terminals can be joined in the hereditary class after deleting C, we have a smaller obstruction. In particular all r matching edges leaving C have different colors (two at a common endpoint already have different colors). By the earlier parity calculation F[C] has at least r edges, and r≤2.

If two crossing F-edges meet the same terminal and there is another F-terminal, the former becomes an F-isolate and the latter an exposed end or isolate of order at most three, so they can be joined. If just two F-edges cross and they both meet the same terminal, the earlier nonisolated five-vertex argument applies. Thus the 4−r F-terminals are distinct. Each is exposed on a path of order one to three after deletion of C. No crossing can be part of a four-cycle since distinct terminals are independent and no vertex of C has two outside neighbors. Nor can a path travel between two crossings outside C, since they have distinct, nonadjacent terminals. A path joining two crossings through C would use four vertices with the terminals as ends and would allow us to join the resulting isolates. Thus the crossing paths are distinct.

Any two retained path orders must sum to at least five, or their ends can be joined. Therefore all orders are at least two and at most one is two. If r=2 the crossing paths can then use at most three vertices of C in total. Each of the four vertices needs positive F-degree. If exactly three are used the last is isolated. If two are used the remaining two support at most one internal edge, contrary to the required two. For r=1, at least one internal F-edge is required, and the unique vertex without an F-crossing must be incident to it. The three crossing paths therefore have retained orders 2,3,3 and were all paths of order four. For r=0 the four crossing paths have retained orders 3,3,3 and either 2 or 3. In every case there are at least three paths of order four. Since the sum of all path orders is one modulo four and every path has order two through four, there must be at least five paths in total. The degree deficiency is at least 2·5+3=13.

Another precise condition applies to the outside terminals A of such a C. Write k=|A| (either three or four), R=G−C, D=R−N_R[A], and Y=V(R) minus A and D. Then α(D)=t−k. Put δ=4(t−k)−|D|≥0. We have |Y|=3k−3+δ. For every nonempty J⊆A let Y_J be the vertices of Y whose neighbors in A lie entirely in J. Then

    |Y_J| ≤ δ + 4(|J|−1).

Indeed an independent set of size t−k+|J| in D together with Y_J could be joined to A minus J, giving a maximum set of R missing the forced members of J. Apply the smaller-order bound to this subgraph. In particular at most kδ vertices of Y hit exactly one terminal. At least 2|Y|−(5k−4)=k−2+2δ do so by the degree bound on A and the four edges going back to C. Hence δ≥1. This argument uses neither enumeration nor the order-seventeen assumption.

For t=5 the all-low clique case can be narrowed further. Four distinct forced terminals are impossible. If there were four, D would be a nonempty clique of order h≤4 and |Y|=13−h. The number of vertices in Y hitting A exactly once is at least 2(13−h)−16=10−2h. Each such vertex is complete to D since it could otherwise replace its unique neighbor in A in a maximum independent set. For h=1 the maximum set of R would be unique, requiring degree sum at least 2·12+4>25. For h=2 or h=3 even one vertex of D has fewer than 10−2h free incidences. For h=4 the required common neighbor gives K5. Thus if t=5 and C is all low, k=3. Only r=1 is possible, since r=0 requires four distinct F-terminals. The three paths meeting C all have order four.

The remaining question is whether any graph of order 4t+1 with t≥5 can satisfy the hereditary decomposition, criticality and these restrictions. The reductions above do not exclude that case or show that every such graph has a four-clique.

## The first unresolved original order

For q=6 let w be the distinguished isolate of the original cycle factor. In a counterexample H=G−N[w] has independence number at most five and at least 21 vertices. For every vertex x of H the graph H−N_H[x] has independence number at most four, so the bound through order twenty forces it to have at most sixteen vertices. Indeed if larger, take any seventeen of them. Thus δ(H)≥|H|−17. At order 23 or larger this exceeds five. At order 22 every vertex would have degree five, requiring the original F to give two neighbors at every surviving vertex, impossible on an order not divisible by four.

Consequently w has three matching neighbors, H has order 21 and independence number five, and its minimum degree is at least four. The three removed cycle vertices cannot leave a singleton or an opposite pair in a block. Before passing to an edge-minimal spanning subgraph, the only two possible remaining cycle factors are

* four intact four-cycles, one three-vertex path and one two-vertex path, or
* three intact four-cycles and three three-vertex paths.

Every endpoint of those paths has degree four and all three matching colors in H. In particular no matching edge to a deleted vertex can come from any such endpoint. Passing to an edge-minimal spanning subgraph of independence number five retains all these endpoint edges, because minimum degree four still holds. The pairwise-disjoint four-clique restriction applies to that critical spanning subgraph. It need not apply to the original noncritical graph.

## Disjoint four-cliques

We use the [common triangle reduction](#common-triangle-reduction) in the full hereditary class.

Two distinct four-cliques cannot meet in one vertex by the degree bound, or in three by the triangle lemma. Suppose they are A∪Z and B∪Z, where each letter denotes a disjoint pair. No A–B edge exists, since it would give a vertex with three neighbors in the opposite four-clique. Both vertices of Z have degree five, so they each have two F-edges and all three matching colors. Write R for the remaining vertices.

Delete Z and identify A with B along a bijection, so there are two new vertices, each representing one vertex from either side. Keep all edges from A and B to R with the indicated reassignments of colors, and put an edge between the two new vertices. All old edges within A,B are discarded unless explicitly retained to represent this edge. Duplicate edges created by identification may be dropped, keeping just one copy since all the required decompositions are closed under deleting edges. A set taking one new vertex can lift it to its two nonadjacent representatives. A set taking neither can add a vertex of Z. Thus it suffices to realize the decomposition, since this reduces the order by four and bounds the new independence number by t−1.

The proof uses two conventions.

* A vertex with no F-edge to R moves freely in the F-decomposition when identified with a vertex of the other pair. If the entire external F-structure is carried by B, keep B as the two new vertices.
* We can exchange two matching colors on any component of their union after discarding internal edges of the six-vertex configuration. Suppose each of the four terminals has one edge of color c in this two-color graph and none of color d. If an alternating path connects A to B, exchange its colors. Now each side has one terminal of each color, so one can pair terminals across the sides having different colors. If no path connects A to B, exchange on all components meeting B. Now all A terminals have color c and all B terminals have color d. Absent terminal edges may be filled out by temporary pendant edges to new, distinct leaves before this argument, and those edges dropped afterwards. This convention concerns only the two colors being exchanged.

### F uses the internal edge of Z

Its two ends must extend to distinct terminals, since F is triangle-free. If one terminal is in each pair, the four-vertex path cannot close since A and B are anticomplete. The two path ends therefore have degree four and each has exactly one external matching edge and no external F-edge. Each unused terminal has two matching edges to Z and a matching edge to its partner, so has only F-edges externally. Pair each path end with the unused terminal across the configuration. Retain the entire external F-structure of the unused terminals, and give the new internal edge a matching color unused by both external matching edges.

If both ends are in A, the path possibly closes via the internal edge of A. All external F-structure is on B. Each vertex of A has exactly one matching edge to Z, with colors c₁,c₂, counted with repetition. The two Z–B matching edges at each vertex of Z have the two other colors. Each vertex of B sees two distinct colors from Z. The multiset of the colors missing at the two B-vertices from these edges is therefore exactly {c₁,c₂}, by counting each color.

If B's internal edge belongs to F, retain it as the new edge. Match the B-vertices with A-vertices by the missing colors just described. Any external matching edge at a B-vertex has its missing color, which is absent externally at the corresponding A-vertex. If B's internal edge is a matching edge, both missing colors coincide with its color. Keep this matching edge as the new edge. No external B-edge uses a matching color and both vertices of A are free externally in that color. This deals also with the unclosed path.

### F does not use the internal edge of Z

That edge has a matching color, say 1. Each member of Z has two F-edges to the four terminals. Up to order, the four counts of these F-edges at the terminals are (2,2,0,0), (2,1,1,0), or (1,1,1,1). The middle pattern gives a five-vertex path and is impossible.

#### Two terminals used twice

These form an F-cycle with Z. If the two are in different pairs, the other two terminals each see colors 2 and 3 from Z and the edge to their partner has color 1. Thus all their external edges are F-edges. Pair a used terminal with an unused terminal across the configuration. Keep the external F-structure, and use color 1 for the new internal edge.

Otherwise the cycle uses A and Z. All external F-structure is on B. Both vertices of A have external matching colors contained in the same two-element set, the complement of the color on A's internal edge. Both B-vertices see colors 2 and 3 from Z. If their internal edge uses a matching color, they have no external matching edges. Replace that internal edge with an edge in the color free at both A-vertices.

If B's internal edge belongs to F, retain it. Any external matching edges of B have color 1. If that color is absent in the two-element set at A, pair arbitrarily. Otherwise write the set as {1,e}, with d the third color. Apply the two-color exchange convention with c=1 and this d, padding missing color-1 edges if needed. Pair the terminals across the sides with different colors in {1,d}. The possible additional external color e at the A-vertices causes no conflict.

#### Every terminal used once

The two F-paths through the two members of Z each have three vertices. The internal edges of A and B must be matching edges, since adding one in F would give a triangle or join the two paths into a path on six vertices. Each three-vertex path is either left alone, extended by one edge to R, or closed through one vertex of R. Each such outside vertex has no further F-edges. Consequently after any pairing the surviving F-edges at the new vertices form a simple bipartite graph of maximum degree two on at most four vertices, hence an allowed graph, after dropping duplicates.

Each terminal sees one matching edge from Z with color 2 or 3, two occurrences of each color overall. It also sees its partner by a matching edge, so there is at most one external matching edge per terminal. Within A, if the two colors seen from Z differ then the same holds within B. Both internal edges must have color 1. The possible external colors are 2,3 once each in each pair. Pair opposite colors and use 1 on the new edge.

In the remaining case the two terminals of A see the same color from Z and the two of B see the other one. The possible external color is constant on each side, since the internal edge has a fixed color as well. If these two possible colors are different, pair arbitrarily and use the third color on the new edge. If they coincide, use the two-color exchange convention with this common color and either other color. Pair opposite colors and use the remaining third color on the new edge.

All cases yield the smaller obstruction, a contradiction. Thus no two four-cliques intersect.
