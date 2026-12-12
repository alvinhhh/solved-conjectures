import Attainment
import Loss

open Finset
namespace TernaryWitness

def minimumLoss (s t : ℕ) : ℕ :=
  if s ≤ 1 then 0 else
    let l := 3 ^ exponent s
    E l t + (s - l) * U l t

variable (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]

/-- For any admissible scale, the same pair attains both formulas. -/
theorem witness_scale {d l s t : ℕ} (hl : l = 3^d)
    (hs : l < s) (hs' : s ≤ 3*l) (hsV : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    ∃ A B : Finset V, A.card = s ∧ B.card = t ∧
      triples A B = proposed l s t ∧ loss A B = ↑(E l t + (s-l)*U l t) := by
  obtain ⟨A, B, ha, hb, h⟩ := attain_balance V hl hs hs' hsV ht
  refine ⟨A, B, ha, hb, ?_, ?_⟩
  · unfold proposed
    dsimp only at h ⊢
    rw [← h, Nat.add_sub_cancel]
  let r := t % (3*l)
  let c := correction l r
  have hlp : 0 < l := by rw [hl]; exact Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have hr : r ≤ t := Nat.mod_le _ _
  have bal : (triples A B : ℝ) + ((3*l-s : ℕ) : ℝ) * c =
      (s : ℝ) * ((t : ℝ) - r) + (r : ℝ)^2 := by
    rw [← Nat.cast_sub hr, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow,
      ← Nat.cast_add]
    exact congrArg Nat.cast h
  have htots := triples_add_loss A B
  rw [ha, hb] at htots
  rw [Nat.cast_add, Nat.cast_mul (s-l)]
  calc
    loss A B = (s : ℝ)*t - triples A B := by rw [← htots]; ring
    _ = (s : ℝ)*t - ((triples A B : ℝ) + ((3*l-s : ℕ) : ℝ)*c) +
        ((3*l-s : ℕ) : ℝ)*c := by ring
    _ = (s : ℝ)*r - (r : ℝ)^2 + ((3*l-s : ℕ) : ℝ)*c := by rw [bal]; ring
    _ = _ := residue_loss hlp hs.le hs' (t := t)

/-- Attainment of the Johnson–Ravi mixed triple formula for all feasible sizes. -/
theorem witness {s t : ℕ} (hs : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    ∃ A B : Finset V, A.card = s ∧ B.card = t ∧
      triples A B = target s t ∧ loss A B = (minimumLoss s t : ℝ) := by
  by_cases h : s ≤ 1
  · obtain ⟨A, B, ha, hb, hc⟩ := attain V hs ht
    refine ⟨A, B, ha, hb, hc, ?_⟩
    have htots := triples_add_loss A B
    rw [ha, hb, hc, target, ite_eq_left h, Nat.cast_mul] at htots
    rw [minimumLoss, ite_eq_left h, Nat.cast_zero]
    exact add_left_cancel (htots.trans (add_zero _).symm)
  obtain ⟨lo, hi⟩ := scale (s := s) (by omega)
  rw [target, minimumLoss, ite_eq_right h, ite_eq_right h]
  exact witness_scale V rfl lo hi hs ht

end TernaryWitness
