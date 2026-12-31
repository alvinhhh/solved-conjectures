# A covering pair and a disjoint pair

Six affinely independent rows forming an antichain in the six-cube,
with a normal w having no zeros and at least two entries of each sign,
have both a covering pair and a disjoint pair.

Write each row as (D,E) on the sign classes X,Y. Its equation is
weight(D)−weight(E)=constant, with strictly positive weights on each
side. Any proper projection has full affine dimension since w has no
zeros. Comparable projections on one side, including equality, force
incomparable projections on the other. This follows from the equation
and the antichain. We may complement all rows in proving the lemma,
since this interchanges the two conclusions.

## A two-coordinate side

First the corresponding five-row configuration in dimension five with
split 3+2 is impossible. Some two-side label is empty or full by full
projection dimension. Its three-side projection must be incomparable
to all four others. Up to complement it is a singleton and the other
projections are among u,v,uv on the two remaining coordinates. All
three must occur by dimension. Comparisons of u and v with uv force
opposite singleton labels on the two-side, with no room for a repetition
of any of the three projections. This cannot give four other rows.

Thus in a 4+2 split no four-side coordinate can be constant except on
one row. Deleting that row and coordinate would give the impossible
3+2 configuration, since the five remaining rows stay affinely independent
and keep the remaining normal coefficients. On the four-side, empty
and full are impossible as that would force all labels on the two-side
to be singletons. At least five distinct four-side projections occur,
and some singleton or triple occurs, all by dimension. There is a strict
inclusion, since otherwise a singleton would leave an antichain of at
least four on the remaining three coordinates (width three), and the
triple case follows by complementation. Hence the two-side weights
differ. Each four-side projection now determines its two-side label
uniquely, so all six projections are distinct. Every strict inclusion
goes from the lighter singleton label to the heavier, called low and
high. Every singleton projection has a strict superset by the deletion
observation, and dually every triple has a strict subset. An extreme
label (empty or full) must occur by dimension, on a pair incomparable
to every other projection.

Complement so the singleton count is at least the triple count. There
are one or two singletons since the extreme pair avoids them.

* Two singletons a,b have equal weights. The extreme pair is cd. Each
  of the other three projections meets ab, avoids containing cd and
  has high label. Their intersections with cd must be distinct. At
  fixed intersection, comparable choices are forbidden and choosing
  a versus b repeats the row difference of the singletons, contradicting
  affine independence. Thus ab itself occurs, and the other two contain
  exactly one of a,b and respectively c,d. Equal high weights now force
  all four weights equal, contradicting the extreme label of cd.
* With just a and no triple, five pairs occur. Name the others b,c,d
  so the missing pair is ad or bc. Then ab,ac have high label, forcing
  equal weights for b,c. Consequently bd,cd have equal labels and
  repeat the difference of ab,ac.
* With just a and one triple, the triple must contain a or no pair
  could be extreme. Write it abc. No three-term chain is possible,
  leaving exactly ad,bc,bd,cd as the four pairs. The low projections
  a,bc and high projections abc,ad imply w_a=w_b+w_c=w_d in positive
  weights. Now bd has weight strictly between low and high, impossible.

## Two triples

No coordinate is constant except on one row by the same 3+2 deletion.
Neither side has empty or full among its projections. Otherwise the
opposite label is incomparable to every other label, making its unique
element or its unique missing element exceptional in this way.

Center each triple at its midpoint and map its singleton vectors to
the three basis vectors by an invertible linear map (the centered
singletons are independent). Complementary pairs go to their negatives.
The transformed six-row matrix has rank at least five. Its plane reads

    λ−μ=t,   λ=±a_i,   μ=±b_j,

where a_i is the positive weight of i minus half its side's total,
and likewise for b_j. Plus means singleton. Any two distinct indices
on a side have strictly negative sum of centered weights. Every index
occurs by full projection dimension.

**If t=0**, the matrix has rank five. Replacing centered weights by
their signs preserves the homogeneous equation, so uniqueness up to
scale forces all nonzero magnitudes equal. Each side has three negative
weights or two negatives and a zero. A zero forces one on each side.

Without zeros all rows are singleton-singleton or pair-pair. Record the
first by their indices and the second by their missing indices as two
nonempty families of edges of a 3 by 3 bipartite graph. Each edge meets
every edge of the opposite family by the antichain. A shared edge gives
complementary rows. Otherwise the larger family has at least three
edges. Two disjoint edges in the smaller family allow at most two in
the larger, and two incident edges allow only the third edge of their
star. A single edge allows only four others. None gives six rows.

With zeros, rows using the zero indices have rank two since the others
have rank at most three on four indices satisfying a nontrivial homogeneous
equation. Hence some such row has matching signs (the two opposite-sign
choices are negatives). Complement to make this row singleton-singleton.
All nonzero-index rows must then be singleton-singleton too, as any
pair-pair row on those indices contains the chosen row. At most three
occur since the four choices form an affine rectangle. At least three
rows therefore use the two zero indices, forcing a complementary pair
among their four sign choices.

**If t≠0**, the matrix is invertible since its affine hull misses zero.
Normalize |t|=1. All centered weights are integers. Indeed replacing
a_i by sin(πa_i) and b_j by −sin(πb_j) solves the homogeneous equation
since sin(πλ)+sin(πμ)=0 and sine is odd. Thus all these sines vanish.

Some zero index occurs with both signs. Otherwise replace each nonzero
weight by its sign. The two expressions on a row with no zero have
equal sign, being nonzero integers differing by one. At a zero index
choose the replacement making its unique occurring signed expression
agree with the other side, whose value there is fixed by t. This gives
a nonzero homogeneous solution, impossible.

Exchange sides and complement as needed so this zero is h on X and
t=1. Write a,b for the two other X coordinates. Both h and ab occur
with Y labels of value −1. The remaining X projections lie on the
chains a⊂ah and b⊂bh, negative at their bottoms and positive at their
tops.

If only one occurring Y label has value −1, it appears precisely on
h and ab. Every other X projection is comparable to one of these, so
the other Y labels are among the three incomparable to that label.
All three must occur by dimension. One is comparable to both others.
Its X projections must therefore avoid the chains used by the other
two labels. Hence each of the three labels uses just one chain and
can appear only once, too few rows.

Otherwise two labels of value −1 must be singletons u,v. Indeed at
most one pair can have negative value, and a singleton and pair are
comparable or complementary, precluding equal nonzero values. Write w
for the last coordinate of Y. Its centered weight is <1. Every Y pair
has value >−1, so must occur, if at all, with ah or bh. At least one
pair occurs by dimension. Its label must be incomparable to every
label at h. Thus h occurs once, say with u, and the only pair is vw.

If vw occurs just once, say at ah, the four rows besides that row and
the row at h have singleton labels. Only ab can take u or v among
them. If w also has value −1 this gives at most three rows. Otherwise
ab takes at most two, and w cannot occur at ab by its value. It can
only use the chain b⊂bh by comparison with vw, giving at most one more.
Hence vw occurs at both ah and bh. Now v,w cannot occur on either
chain by comparison with vw, and u has value −1. The remaining three rows must be ab with u,v,w. Finally
(ab,u) and (ah,vw) cover, while (h,u) and (ab,v) are disjoint.

This proves the geometric lemma and excludes six rows at the selected
minimum. No stationarity assertion was transferred between supports.
