import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Log

namespace TernaryWitness

abbrev Block (d : ℕ) := Fin d → ZMod 3

theorem block_card (d : ℕ) : Fintype.card (Block d) = 3 ^ d := by
  simp [Block, ZMod.card]

variable (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]

theorem coordinates {d : ℕ} (hd : 3 ^ d < Fintype.card V) :
    ∃ k : ℕ, Nonempty ((Block k × (ZMod 3 × Block d)) ≃ₗ[ZMod 3] V) := by
  let n := Module.finrank (ZMod 3) V
  have hc : Fintype.card V = 3 ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hdn : d < n := by
    by_contra! h
    rw [hc] at hd
    exact hd.not_ge (Nat.pow_le_pow_right (by decide) h)
  refine ⟨n - (d+1), FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_⟩
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
  change n - (d + 1) + (1 + d) = n
  omega

end TernaryWitness

namespace TernaryWitness

def exponent (s : ℕ) : ℕ := Nat.log 3 (s - 1)

theorem scale {s : ℕ} (hs : 2 ≤ s) :
    3 ^ exponent s < s ∧ s ≤ 3 * 3 ^ exponent s := by
  have lo := Nat.pow_log_le_self 3 (x := s-1) (by omega)
  have hi := Nat.lt_pow_succ_log_self (b := 3) (by decide) (s-1)
  rw [pow_succ] at hi
  unfold exponent
  omega

end TernaryWitness
