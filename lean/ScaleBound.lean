import ScaleIndividual
import ScaleNumeric
import ScaleSharp

namespace VoteScale
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- If a positive weight separates the two classes, the upper class has at
most twice its share of total weight in aggregate Shapley–Shubik power. -/
theorem ordered_weights (w : α → ℕ) (G : Finset α) (d T : ℕ) (hd : 0 < d)
    (hG : ∀ i ∈ G, d ≤ w i) (hs : ∀ i ∉ G, w i ≤ d)
    (ht : 0 < T) (hu : T ≤ ∑ i, w i) :
    (∑ i ∈ G, index w T i) ≤ 2 * ((∑ i ∈ G, w i : ℕ):ℚ) / ((∑ i, w i : ℕ):ℚ) := by
  have hp : (∑ i ∈ G, index w T i) ≤ 1 := by
    have hn : 0 ≤ ∑ i ∈ Gᶜ, index w T i := sum_nonneg (fun i _ => index_nonneg w T i)
    have he := sum_add_sum_compl G (index w T)
    rw [efficient w T ht hu] at he
    exact (le_add_of_nonneg_right hn).trans_eq he
  have hc : (((∑ i ∈ Gᶜ, w i : ℕ):ℚ) + (↑(G.card * d) : ℚ)) * (∑ i ∈ G, index w T i)
      ≤ ((∑ i ∈ G, w i : ℕ):ℚ) + (↑(G.card * d) : ℚ) := by
    rw [← Nat.cast_add, ← class_sum w G d hG hs, ← capped, mul_sum, Nat.cast_sum,
      Nat.cast_mul, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    exact (individual w d T i hd (hG i hi)).trans
      (add_le_add (sub_le_self _ zero_le_one) le_rfl)
  have hw : (0:ℚ) < ((∑ i, w i : ℕ):ℚ) := by exact_mod_cast lt_of_lt_of_le ht hu
  rw [le_div_iff₀ hw, mul_comm, ← sum_add_sum_compl G w, Nat.cast_add, add_comm]
  exact proportion_bound _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast class_le w G d hG) hp hc

/-- The variable small-voter model of Gafni, Lavi and Tennenholtz, Section 7.
The threshold need not be a multiple of the minimum voter weight. -/
theorem unequal_units (w : α → ℕ) (G : Finset α) (s T : ℕ) (hs : 0 < s)
    (hG : ∀ i ∈ G, 2*s ≤ w i) (hsmall : ∀ i ∉ G, s ≤ w i ∧ w i < 2*s)
    (ht : 0 < T) (hu : T ≤ ∑ i, w i) :
    (∑ i ∈ G, index w T i) ≤ 2 * ((∑ i ∈ G, w i : ℕ):ℚ) / ((∑ i, w i : ℕ):ℚ) := by
  apply ordered_weights w G (2*s-1) T (by omega) _ _ ht hu
  · intro i hi
    exact le_trans (Nat.sub_le _ _) (hG i hi)
  · intro i hi
    have hw := (hsmall i hi).2
    omega

#print axioms ordered_weights
#print axioms unequal_units
#print axioms sharp_family
end VoteScale
