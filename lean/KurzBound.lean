import KurzReal
import KurzGrowth
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Kurz
open Finset

/-- The one-norm in Conjecture 1 uses a sum over voters, with no averaging. -/
def error {α : Type} [DecidableEq α] [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ i, |banzhaf w i - w i|

theorem total_positive (m : ℕ) (hp : 0 < m) :
    0 < ∑ i, swingsAtHalf (normalized m) i := by
  simp_rw [real_swings m hp]
  rw [← Rat.cast_sum, swings m hp]
  have hc : 0 < Nat.choose (2*m) m := Nat.choose_pos (by omega)
  positivity

private theorem pair_lower (k m : ℕ) (hm : m = 2*k+1) (a : Fin m) :
    2 * (Nat.choose (2*k) k : ℝ)^2 / ((m : ℝ) * (Nat.choose (2*m) m : ℝ)) -
      2 / (4 * (m : ℝ)^2) ≤
    |banzhaf (normalized m) (.inl a) - normalized m (.inl a)| +
    |banzhaf (normalized m) (.inr a) - normalized m (.inr a)| := by
  have hp : 0 < m := by omega
  have he : (raw (weight m) (quota m) (.inl a) : ℝ) -
      (raw (weight m) (quota m) (.inr a) : ℝ) = 2 * (Nat.choose (2*k) k : ℝ)^2 := by
    exact_mod_cast excess k m hm a
  apply le_trans _ (add_le_add (le_abs_self _) (neg_le_abs _))
  rw [banzhaf_as_counts m hp, banzhaf_as_counts m hp, norm_high, norm_low m hp, ← he]
  exact le_of_eq (by ring)

/-- Summing the signed difference for disjoint pairs avoids a symmetry assumption. -/
theorem error_lower (k m : ℕ) (hm : m = 2*k+1) :
    2 * (Nat.choose (2*k) k : ℝ)^2 / (Nat.choose (2*m) m : ℝ) -
      1 / (2 * (m : ℝ)) ≤ error (normalized m) := by
  have hp : 0 < m := by omega
  have hc : 0 < Nat.choose (2*m) m := Nat.choose_pos (by omega)
  unfold error
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun a _ => pair_lower k m hm a))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

/-- Every proposed constant fails for arbitrarily large positive normalized games.
The two exhibited labels attain the actual maximum and minimum of the weights. -/
theorem counterexamples (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ (m : ℕ) (w : Voter m → ℝ) (u v : Voter m),
      N < m ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, w i ≤ w u) ∧ (∀ i, w v ≤ w i) ∧
      0 < (∑ i, swingsAtHalf w i) ∧
      w u / w v = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) ∧
      C * w u * (w u / w v) < error w := by
  obtain ⟨k, hk, hb⟩ := growth C hC N
  let m := 2*k+1
  have hp : 0 < m := by dsimp [m]; omega
  let a : Fin m := ⟨0,hp⟩
  have e := norm_extrema m hp a
  refine ⟨m, normalized m, .inl a, .inr a, ?_, fun i => (e i).1, norm_sum m hp,
    fun i => (e i).2.2, fun i => (e i).2.1, total_positive m hp, norm_span m hp a, ?_⟩
  · dsimp [m]; omega
  · rw [norm_span m hp, norm_high]
    exact lt_of_lt_of_le hb.1 (error_lower k m rfl)

/-- The dimension-independent estimate of Kurz, Conjecture 1, is false.
It already fails when the voter set consists of two labelled classes of equal size. -/
theorem no_constant :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (w : Voter m → ℝ) (u v : Voter m),
        (∀ i, 0 < w i) → (∑ i, w i) = 1 →
        (∀ i, w i ≤ w u) → (∀ i, w v ≤ w i) →
        error w ≤ C * w u * (w u / w v) := by
  rintro ⟨C,hC,h⟩
  obtain ⟨m,w,u,v,_,hw,hs,hmax,hmin,_,_,he⟩ := counterexamples C hC 0
  exact he.not_ge (h m w u v hw hs hmax hmin)

#print axioms total_positive
#print axioms error_lower
#print axioms counterexamples
#print axioms no_constant
end Kurz
