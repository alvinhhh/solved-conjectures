# Lifting a prescribed root ladder

`IdempotentCentralizers.Problem.lift` addresses the sufficiency direction of the criterion in [the length criterion](LENGTH.md), equations (1)–(3). The statement allows arbitrary types of points and roots and every positive length, including one. It uses only Init.

* The idempotent is `base ∘ root`, with `root (base r) = r`. For an arbitrary idempotent take its fixed points as the root type, the idempotent as projection and subtype inclusion as section.
* `Route` records the root arrows, their round trips and the four partial composites by recurrence. Edge indices start at zero. `Problem` specifies the induced actions on roots and fibres and the four lag equations. The proof derives the intertwining laws for partial composites.
* `Valid` is the union in (2), including the distinguished row at every root. `Capacity` expresses (3) by injections on the nondistinguished rows within each tag. The coding function is total with unrestricted values off that domain. Fibre injections can be combined by choice, using the base of the tag as a default.
* The proof constructs the retractions, sending unused points to their roots. It proves both edge rules preserve validity, identifies the two endpoint charts, and transfers the rules to the original point type. `Realization` records the two round trips, endpoint dynamics, commutation with the idempotent, prescribed root arrows and both full composites by trajectory recurrences.

The converse, cardinal arithmetic, the unrestricted shift bound in [the shift theorem](PROOF.md) and the enumeration results are outside this formalization.
