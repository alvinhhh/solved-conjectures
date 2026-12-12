/- Modified flat export of PrimeNumberTheoremAnd v4.35.0 (Apache-2.0).
   Module path and local imports changed; lemma commands use theorem.
   See third-party/PrimeNumberTheoremAnd/PROVENANCE.md and LICENSE. -/
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
