# Reproducing the Lean proofs

[Catalogue](../README.md) · [Audited declarations](proofs.json)

The [toolchain](lean-toolchain) pins Lean 4.35.0. The [Lake manifest](lake-manifest.json) locks mathlib to [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and records each transitive dependency.

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. From this directory in a fresh clone run

```sh
lake exe cache get
lake env python3 -B check.py
```

The first command fetches the dependencies and mathlib build cache. The second checks the compiler version and package Git revisions, recompiles the local sources in a temporary directory with warnings treated as errors, and imports the resulting modules into a separate file. It runs `#print axioms` on each declaration listed in [proofs.json](proofs.json). The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Finally, the checker calls `replayFromImports` from the pinned toolchain’s `LeanChecker` separately for each compiled module. This is the kernel replay used by `leanchecker`. Each call checks the exact object path. The checker fingerprints the compiler outputs, including any server and private parts, and confirms that they remain unchanged through the audit.

To check a single module and its local dependencies, pass the module name. For example,

```sh
lake env python3 -B check.py Periods
```

Ordinary development builds use `lake build`. The audit ignores previous local proof builds. It relies on the pinned Lean toolchain and imported libraries. The kernel checks formal statements. Each result page explains how those statements match the cited question and identifies any claims outside the formalization.
