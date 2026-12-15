import ToeplitzAnswer
import Mathlib.Data.Finset.Max

/-! Integer separation from binary independence within each layer. -/
namespace ToeplitzBits.Layers
open Finset

variable {C I : Type*} {lev : C → ℕ} {D : C → I → ℤ}

/-- No nonempty binary sum in a layer has all its coordinates even. -/
def Independent (S : Finset C) (level : C → ℕ) (columns : C → I → ℤ) : Prop :=
  ∀ (m : ℕ) (T : Finset C), T ⊆ S → T.Nonempty → (∀ c ∈ T, level c = m) →
    ∃ i, ¬ (2 : ℤ) ∣ ∑ c ∈ T, columns c i

private theorem lower_even (d : ℕ) (pos : 0 < d) (u v : ℤ) :
    (2 : ℤ) ∣ u * 2^d * v := by
  have p : (2 : ℤ) ∣ 2^d := dvd_pow_self _ (by omega)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right p _) _

/-- Scale by the largest active power. Only that layer survives modulo two. -/
theorem signed_separation {S A : Finset C} (h : Independent S lev D)
    (sub : A ⊆ S) (sign : C → ℤ) (hs : ∀ c ∈ A, sign c = 1 ∨ sign c = -1)
    (zero : ∀ t : ℕ, (∀ c ∈ A, lev c ≤ t) →
      ∀ i, ∑ c ∈ A, sign c * 2^(t - lev c) * D c i = 0) :
    A = ∅ := by
  classical
  by_contra hn
  obtain ⟨x,hx,top⟩ := exists_max_image A lev (nonempty_iff_ne_empty.mpr hn)
  let t := lev x
  let T := A.filter fun c => lev c = t
  obtain ⟨i,hi⟩ := h t T (fun c hc => sub (mem_filter.mp hc).1)
    ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ (fun c hc => (mem_filter.mp hc).2)
  apply hi
  change (2 : ℤ) ∣ ∑ c ∈ A.filter (fun c => lev c = t), D c i
  rw [sum_filter]
  have hd : (2 : ℤ) ∣ (∑ c ∈ A, sign c * 2^(t - lev c) * D c i) -
      (∑ c ∈ A, if lev c = t then D c i else 0) := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun c hc => ?_
    by_cases e : lev c = t
    · rw [ite_eq_left e, e, Nat.sub_self, pow_zero, mul_one]
      rcases hs c hc with s|s
      · simp [s]
      · exact ⟨-D c i, by rw [s]; ring⟩
    · rw [ite_eq_right e, sub_zero]
      exact lower_even _ (Nat.sub_pos_of_lt (lt_of_le_of_ne (top c hc) e)) _ _
  rwa [zero t top i, zero_sub, dvd_neg] at hd

/-- A common integer transformation takes every selected column to a
power-of-two scaled column with the same nonzero numerator. -/
theorem extracted_separation {S A : Finset C} (h : Independent S lev D)
    (sub : A ⊆ S) (sign : C → ℤ) (hs : ∀ c ∈ A, sign c = 1 ∨ sign c = -1)
    (Z : C → I → ℤ) {q : ℤ} (hq : q ≠ 0)
    (eq : ∀ c ∈ S, ∀ i, 2^lev c * Z c i = q * D c i)
    (hz : ∀ i, ∑ c ∈ A, sign c * Z c i = 0) : A = ∅ := by
  apply signed_separation h sub sign hs
  intro t ht i
  apply mul_left_cancel₀ hq
  rw [mul_zero, mul_sum]
  calc
    _ = ∑ c ∈ A, 2^t * (sign c * Z c i) := by
      refine sum_congr rfl fun c hc => ?_
      calc
        _ = sign c * 2^(t - lev c) * (q * D c i) := by ring
        _ = sign c * (2^(t - lev c) * 2^lev c) * Z c i := by
          rw [← eq c (sub hc) i]; ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (ht c hc)]; ring
    _ = 0 := by rw [← mul_sum, hz, mul_zero]

end ToeplitzBits.Layers

#print axioms ToeplitzBits.Layers.Independent
#print axioms ToeplitzBits.Layers.signed_separation
#print axioms ToeplitzBits.Layers.extracted_separation
