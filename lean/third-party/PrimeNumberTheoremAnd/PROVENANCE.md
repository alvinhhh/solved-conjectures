# PrimeNumberTheoremAnd flat source selection

Source by Alex Kontorovich and the PrimeNumberTheoremAnd contributors, under the
[Apache License 2.0](LICENSE). The Wiener source also credits Michael Stoll's
EulerProducts proof. All selected source attribution and comments are retained.

Upstream v4.35.0 is commit `127b50e33f6033e2147921167a117af96d9ba4ea`. Its Lean release is
4.35.0 and mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`.
[Original files and hashes](UPSTREAM-SELECTION.md) identify the pinned sources.

The selection omits Architect imports and blueprint annotations in
SmoothExistence and Wiener. Wiener retains original lines 1–312 and 388–2464,
ending at WeakPNT. Its omitted block had two unused unproved Fourier bounds,
an absolute continuity definition and a corollary. The retained proofs use W21.

This export makes three additional mechanical changes. Module paths and exact
local import tokens are remapped as below. Every declaration command `lemma`
becomes `theorem` (26 in Sobolev, 12 in Fourier, 2 in SmoothExistence, and 142
in Wiener). Theorem names, statements, attributes and proof bodies are retained.
The direct Batteries.Tactic.Lemma import and the two lang.lemmaCmd options are
removed because the optional command spelling is no longer needed. Each file
has a prominent modification notice. No dependency or checking rule is relaxed.

| Selected module | Flat module |
| --- | --- |
| `PrimeNumberTheoremAnd.Mathlib.Analysis.Asymptotics.Asymptotics` | `PNTAsymptotics` |
| `PrimeNumberTheoremAnd.Mathlib.Algebra.Notation.Support` | `PNTSupport` |
| `PrimeNumberTheoremAnd.Sobolev` | `PNTSobolev` |
| `PrimeNumberTheoremAnd.Fourier` | `PNTFourier` |
| `PrimeNumberTheoremAnd.SmoothExistence` | `PNTSmoothExistence` |
| `PrimeNumberTheoremAnd.Wiener` | `PNTWiener` |

| Flat source | SHA-256 |
| --- | --- |
| `lean/PNTAsymptotics.lean` | `4e695174e59f555f1cd847235cfab67d8d6908d43aeb207930c11c69b49aab03` |
| `lean/PNTSupport.lean` | `1d5e2ab87856d23e7194ec33fab6728353aecf64dc7aa75800fcd768c6b5749e` |
| `lean/PNTSobolev.lean` | `26e2e683aa43b14e92f7d580fbdeb12cc514f3ce18ecfb5d65215dcfaad14cf4` |
| `lean/PNTFourier.lean` | `1f065b432441509c642b42a594ba05b885cf612dc804f7a83caa473269909853` |
| `lean/PNTSmoothExistence.lean` | `032e7f2999215d706aaa11cf51fe7ed1dd7955b36d34f06a98bdeae05fabddac` |
| `lean/PNTWiener.lean` | `c044b8c442a5c110f06019fa9070f16f11b8108554ba39a33bf51c3dac1ea7e5` |
