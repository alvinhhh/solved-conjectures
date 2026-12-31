# A dimension bound on a tree of odd cuts

Let a finite bipartite graph of *assignment edges* have sides $L$ and $R$. Partition $R$ into a set $D$ of auxiliary vertices and $N$ disjoint named pairs of terminals. Let $|L|-|D|=2k$ with $k\ge2$. A state is a matching of assignment edges covering $L$, $D$, and exactly the terminals of some collection of whole pairs. Thus exactly $k$ pairs are selected.

We are given a nonempty family of states. Each terminal pair is selected in at least one state. Retain only the assignment edges used in at least one state. Locate the vertices at nodes of a finite tree, keeping the terminals of each pair at the same node. Every tree edge separates an odd number of vertices on each side and is crossed by exactly one assignment edge of each state. The one-node tree is allowed.

Consider all real prices $p_z$ at the vertices and lengths $q_e$ on tree edges, subject only to
$$
 p_r-p_l=\sum_{e\in [l,r]}q_e
 \qquad(lr\text{ a retained assignment edge},\ l\in L,\ r\in R),
 \tag{1}
$$
where $[l,r]$ is the path between their nodes. Lengths may have either sign. The weight of terminal pair $i=\{a,b\}$ is $w_i=p_a+p_b$.

**Tree lemma.** The image of this linear system in the weight coordinates $w$ has dimension at most $3k-2$.

## 1. Local counts

We may suppose that every retained edge is internal to a node or joins neighbors in the tree. For an edge $lr$ passing through one or more intermediate nodes, introduce at each of them its own new auxiliary right vertex and left vertex. Replace $lr$ by segments from left to right along its path. In states using $lr$, use all these segments. In the other states match each new right vertex to its new left partner at the same node. The new prices at each intermediate node are both $p_l$ plus the lengths up to that node. Hence every original price vector extends, with all weights unchanged. This operation preserves the hypotheses, including oddness and the crossing count. Drop any unused internal edges.

At node $v$, write $d_v=|L_v|-|D_v|$ and let $t_v$ be its degree in the tree. The number
$$
                      c_v=(d_v+t_v)/2
$$
is a nonnegative integer. Indeed, orient each crossing from left to right in a state. If $a_v$ pairs are selected at $v$ and $o_v$ crossings leave it, counting the internally matched vertices gives
$$
                       c_v=a_v+o_v.                              \tag{2}
$$
Also $\sum_v c_v=k+|E_{\rm tree}|$.

If $c_v=0$, no pair is located there and all incident crossings enter $v$ in all states. There is a neighbor since $k>0$. Contract one incident tree edge $e$. First subtract $q_e$ from every vertex price at $v$ and from every length incident to $v$. This preserves (1) because the only assignment edges leaving the node as undirected edges are directed into it. It also preserves every weight. Now $q_e=0$ and contraction is legitimate. The remaining cuts are unchanged. Repeating leaves $c_v\ge1$ everywhere. We retain the same notation for the reduced system.

## 2. Information at a cut

Call a tree edge fixed if its crossing has only one possible direction. All others are reversible. Delete the fixed edges and root each resulting tree arbitrarily. The connected pieces, joined by the directed fixed edges, form a directed tree. In particular we may process the pieces in a topological order.

For each possible direction $u\to v$ of an edge $e$, choose a reference crossing $l_0r_0$ in that direction. By (1), for every crossing $lr$ in that direction,
$$
                         p_l-p_{l_0}=p_r-p_{r_0}.
$$
Call this list of differences the message from $u$ to $v$. If $e$ is reversible, at either end form the sum of the local left price of the reference going out and the local right price of the reference coming in. These two sums agree by (1), since both equal the sum of the two reference left prices plus $q_e$. Denote the common sum by $b_e$.

We will specify a list of real linear forms on the solution space that determines all the weights. Let $f_v$ count fixed outgoing edges at $v$, and let $\epsilon_v=1$ if $v$ has a parent in its piece and $0$ otherwise. The number of forms used at $v$ will be at most
$$
            2c_v-f_v-\epsilon_v-\mathbf 1_{\{c_v=1\}}.          \tag{3}
$$

Process a piece after all messages on its incoming fixed edges have been determined. In an upward pass, determine the message of each nonroot to its parent, using only local forms, incoming fixed messages and messages from its children. In a downward pass, each nonroot additionally receives the parent's message and $b_e$ on the parent edge. Determine the local weights, all outgoing fixed messages, and the messages and sums $b_e$ to its children. The root performs this second step without any parent data. We verify that this is possible, with choices of forms depending only on the given states and graph.

## 3. Nodes with $c_v\ge2$

Make groups of the local vertices by joining the endpoints of each internal edge and joining all possible receiving right endpoints of each incoming direction **except the one from the parent**. The latter joins use a separate set of endpoints for each child and each fixed incoming edge. Take connected components of these joins, including isolated vertices. All price differences within each group are determined during the upward pass, because internal edges give equality and the other joins use known messages.

For a group $G$ put
$$
 u_G=|L\cap G|-|D\cap G|+
 \#\{\text{incoming directions used to form groups with recipients in }G\}.
$$
In the last term an incoming direction counts once, regardless of how many recipients it has. Their recipients all belong to one group by definition. For each state we have
$$
 u_G+\mathbf1_{\{\text{parent sends into }G\}}=
 \#\{\text{selected terminal endpoints in }G\}
 +\#\{\text{crossings leaving from }G\}
 +\#\{\text{counted incoming directions absent in this state}\}.      \tag{4}
$$
In the final term count only the directions included in $u_G$. This follows by counting matched left and right vertices in $G$. At a nonroot, some state sends out to the parent by reversibility. Using it in (4) gives $u_G\ge0$ for every group. At a root the same follows in every state.

Specify one representative price for each group with $u_G>0$. Their number is at most
$$
                        \sum_G u_G=d_v+t_v-f_v-\epsilon_v.
$$
This is (3). In a state sending to the parent, the sending vertex belongs to a positive group by (4). All its prices are therefore known. This provides the entire upward message.

In the downward pass at a nonroot, the outgoing reference price toward the parent is already known. Subtract it from $b_e$ to obtain the incoming reference price, and use the incoming message to determine every possible receiving price from the parent. This determines all prices in any group that can receive from the parent. The groups left undetermined have $u_G=0$ and never receive from the parent. By (4), none contains a selected terminal endpoint or sends out a crossing in any state. Nor can it contain a receiving endpoint from a child, since that child's incoming direction is absent in some state by reversibility. Consequently we know every price needed for the local weights, outgoing messages and sums to children.
## 4. Nodes with $c_v=1$

There is a saving of one parameter. Define
$$
       A=\sum_{l\in L_v}p_l-\sum_{r\in D_v}p_r+
             \sum_{e\text{ admitting an incoming direction}}P_e ,
$$
where $P_e$ is the receiving reference price at $v$. In a state, let $\delta_e$ denote the message entry for an actual incoming crossing. Internal prices cancel in the difference of the first two sums. By (2), there are only two possibilities.

* One pair $i$ is selected and all edges enter. Then
  $w_i=A+\sum_{e\text{ entering}}\delta_e$.
* No pair is selected and exactly one edge $h$ goes out, sent by $l$. Then
  $p_l+\mathbf1_{\{h\text{ reversible}\}}P_h=A+\sum_{e\ne h}\delta_e$,
  omitting the term involving $P_h$ when there is no incoming direction on $h$.

In particular the outgoing message on $h$ is obtained by subtracting the second formula for a state using the reference from the formula for a state using any desired outgoing crossing. This uses only incoming messages on the other edges. It provides the upward message without using the parent's message.

If there is a fixed outgoing edge, it is the only possible outgoing direction. There are no reversible edges at the node, no local pairs and no forms are needed. Otherwise a root specifies $A$ as its one form. A nonroot specifies nothing. It can recover $A$ from the second formula at the reference outgoing crossing to its parent, whose left side is precisely $b_h$. Thus (3) holds. Now the first formula determines every local weight, and the second at an outgoing reference to a child determines the required sum on that edge. The differences already described give all remaining messages. Each state used in these calculations exists by how the references and retained edges were chosen.

## 5. Total number of forms

Let $h$ be the number of remaining tree edges and $s$ the number of nodes with $c_v=1$. The sum of $f_v+\epsilon_v$ over the tree is $h$. Thus (3) gives at most
$$
                      2(k+h)-h-s=2k+h-s
$$
forms. There are $h+1-s$ nodes with $c_v\ge2$, and
$$
                  h+1-s\le\sum_v(c_v-1)=k-1.
$$
The weight vector is determined by at most $3k-2$ linear forms, proving the lemma.
