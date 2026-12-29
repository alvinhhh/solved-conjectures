# Testing a certificate

Run `python3 -IB verify.py example.json`. Success prints the two degrees
and orders and returns exit status zero. Rejection names the failed
condition and returns one. A failed certificate rules out only the
specified labeling or matching decomposition.

Number vertices from zero through $n-1$. Supply each undirected edge
once. The graph must be simple, connected and regular of positive degree.

## Matchings at the endpoint

This certificate embeds the four-cycle in a host of order six.

```json
{"kind":"endpoint","n":4,"edges":[[0,2],[0,3],[1,2],[1,3]],
 "left":[0,1],"matchings":[[2,3],[3,2]],"reference":0}
```

Each matching row lists the images of the left vertices in the given
order. The right part is their complement. The rows must be bijections
and partition all the edges. The reference is the zero-based index of
the matching used to identify the parts. The test compares the two
orders of composition for every pair of resulting permutations.

## Directed labels below the endpoint

The triangle embeds in the complete graph on the Klein four-group.
All three directions in this certificate are self-inverse.

```json
{"kind":"strict","n":3,"edges":[[0,1],[0,2],[1,2]],
 "opposite":[0,1,2],
 "arcs":[[0,1,0],[1,0,0],[0,2,1],[2,0,1],[1,2,2],[2,1,2]]}
```

The list `opposite` specifies an involution of the label numbers. Each
triple contains the tail, head and label of a directed edge. Every
directed edge must occur exactly once, labels at a tail are distinct,
and reverse edges carry opposite labels.

The verifier constructs the connected components of the missing steps.
It checks one step per label and distinct tails in every component,
constructs the translations, checks their inverse rules and tests
commutation at each input vertex. The bounded tests also check the
resulting permutations on the omitted vertices.
