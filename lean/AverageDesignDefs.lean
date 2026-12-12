import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Transport.Average

structure Packing (k : ℕ) {L : ℕ} (P : Finset (Finset (Fin L))) : Prop where
  size : ∀ B ∈ P, B.card = k
  pair : ∀ {B C}, B ∈ P → C ∈ P → ∀ {i j : Fin L}, i ≠ j →
    i ∈ B → j ∈ B → i ∈ C → j ∈ C → B = C
  row : ∀ i : Fin L, (k - 1) * (P.filter (fun B => i ∈ B)).card ≤ L - 1

end Transport.Average
