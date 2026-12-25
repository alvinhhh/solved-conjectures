# Adjustment cost for batched arrivals under a common order

[OP-4470](https://rainwangphy.github.io/aftd-platform/problems/#OP-4470) is proposed by AFTD. The source card specifies n owners, arbitrary insertion ranks and a complete allocation after each batch. Every round of n consecutive goods starting at ranks 1, n+1, 2n+1, … has distinct owners, including the final short round. This property is imposed only after each batch. The cost from one allocation to the next counts the old goods whose owners changed.

**The answer is yes.** One online policy works for every horizon. For fixed n≥2 it costs at most (4+8n)h√t at batch t. For every T≥5n² and h≥1, a fixed input forces at least h T√T/(8·5^(3/2)n) changes in total, even for a planner who knows the whole input. The lower bound also holds pathwise for randomized feasible allocations.

## Online policy

At time t let L=⌈√t⌉. Maintain an ordered list of contiguous nonempty blocks. Process the h incoming goods left to right in the resulting ranking. Insert each just after its current predecessor in the predecessor's block. If there is no predecessor, insert it at the front of the first block, creating a block if the order was empty. Whenever a block reaches 2L+1 goods, split it into consecutive pieces of sizes L and L+1. The size bound 2L holds initially in the batch by monotonicity of L, and after each insertion by construction.

Write B_t for the final block count and B_0=0. Let s=⌊t/4⌋. Of the final blocks, at most B_s survive from time s without splitting. Each other final block was born from a split in some batch u>s and has size at least ⌈√u⌉>√t/2, since blocks only grow until they split. The sole exception to creation by a split is the initial block if s=0, and then its size is at least 1>√t/2 for t≤3. Thus

    B_t ≤ B_s + 2h√t ≤ 4h√t

by induction, using ht total goods and √s ≤ √t/2.

Label goods within each block cyclically 1,…,n beginning at its left endpoint. For each global round crossing any block boundary replace its labels by 1,2,… in rank order within that round. These rounds are disjoint. All others consist of a consecutive subword of a single cycle, so their labels are distinct even for a partial round.

At most h blocks present at the start of the batch receive new goods or are split, since each such original block requires at least one first insertion in it. Charge all their old goods, at most 2hL. Elsewhere local labels are unchanged, and only rounds crossing boundaries before or after the batch can contribute. There are at most B_{t−1}+B_t such rounds, each of length at most n. The bound follows from 2hL+n(B_{t−1}+B_t)≤(4+8n)h√t.

## Fixed input

Put q=n⌊√(T/5)/n⌋≥n and M=hq. Construct M contiguous intervals each containing q left goods followed by q right goods in 2q² batches by appending goods. These 2q original goods in each interval are its anchors. In each of q stages issue the following three runs.

1. For q batches insert one good at the very front and h−1 at the very end.
2. For q batches insert one good in each of h distinct intervals, covering every interval exactly once in a fixed order. Within its interval insert just before the first right anchor. Thus older inserted middle goods stay between the left and right anchors.
3. Repeat the first run for q batches.

Use any remaining T−5q² batches to append goods. The commands depend only on n, T and h, independently of the allocations. Throughout each stage an interval includes the two anchor groups and all middle goods already inserted there. It is contiguous, and any two intervals are disjoint.

## Lower bound for one interval in one stage

Fix one interval and one stage. Each outside run supplies q observed post-batch orders. Partition each run into q/n disjoint groups of n consecutive observations. If either run has no group on which the interval's entire owner word is constant, each group in that run contains an internal transition changing some old good of the interval. This already costs q/n changes. The word includes the middle goods, which stay in place relative to the anchors during each outside run.

In the remaining case choose one constant group in each run, separately for this interval. Its left endpoint advances by exactly one rank at each step of a group. Every length-n window contained in the interval thus starts at a global round boundary at one of its n observations. It is a full round then and contains all n owners. Since the word is fixed within the group, every length-n window of the word contains all n owners. Adjacent such windows lose and gain the same owner, so the word repeats a permutation of the n owners.

Compare the first observation in each chosen group. Index interval positions from 0, writing the two words as permutations P and Q applied to residues modulo n. A left anchor at position j keeps its position j, whereas a right anchor at j moves to j+1. For each residue r there are exactly q/n anchors of each kind at old positions congruent to r. Since Q(r) and Q(r+1) differ, either every such left anchor changes between the two observations or every such right anchor changes. Thus at least q anchors change in this interval. These differing endpoints require separate old-good changes within the stage.

In either case the charge is at least q/n. Intervals are disjoint and the q stages use disjoint sets of transitions. Summing over all M=hq intervals and stages gives hq³/n. The stated bound uses q≥√(T/5)/2, valid for T≥5n². No step chooses future insertion ranks using observed allocations, and the argument uses no invariance of the assignment policy over time.

## Checks and interpretation

For a common strict order, the round condition is equivalent to all prefix owner counts differing by at most one. Full aligned rounds force equality at multiples of n, and a partial round can increase each count at most once. Conversely, at every multiple of n all counts must coincide, so a repeated owner before the next multiple would violate the prefix bound. The prefix condition is SD-EF1: removing the highest-ranked good from the other bundle reduces each of its positive prefix counts by one, the most any single deletion can achieve. For input independent of the random seed, a single uniform permutation of owner names used for the entire input also gives uniform per-good marginal probabilities without changing any adjustment count.

The small independent checks in [verify.py](verify.py) cover 27,720 rank-set histories across n=2,3,4, four complete constructed schedules through 960 goods, and exact minimization for a single interval under every pair of starting offsets for (n,q)=(2,4) with 0–3 prior middle goods and (3,3) with 0–1. The dynamic program drops all constraints outside that interval and between the two padding runs, charging only Hamming distance on shared goods for the attack. The resulting respective minima were 3 and 2, both above q/n. These are finite checks; the proof above is separate.
