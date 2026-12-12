import PlaneBase
import Mathlib.Data.Nat.Choose.Sum

/-! Preservation of subset sum bounds under damping by a finite block family. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

def damp (D : Family α) (p t : ℝ) (E : Finset α) : ℝ :=
  Real.exp (-t * (hit D E / p))
def comp (D : Family α) (p t : ℝ) : ℝ :=
  ∑ E ∈ (univ : Finset α).powerset, (-1:ℝ)^E.card * damp D p t E
def remTime (D : Family α) (p t : ℝ) : ℝ :=
  ∑ E ∈ (univ : Finset α).powerset with E.Nonempty,
    (-1:ℝ)^(E.card+1) / (hit D E / p) * damp D p t E

section
omit [Fintype α]

/-- Keep the multiplier fixed as blocks are inserted. The two old sums correspond
to retaining all of M and removing the newly inserted block from M. -/
private theorem insert_step (D : Family α) (L : Finset α) (hL : L ∉ D)
    (z : ℝ) (c : Finset α → ℝ) (M : Finset α) :
    ∑ E ∈ M.powerset, c E * z ^ hits (insert L D) E =
      z * (∑ E ∈ M.powerset, c E * z ^ hits D E) +
      (1 - z) * (∑ E ∈ (M \ L).powerset, c E * z ^ hits D E) := by
  have hf : (M \ L).powerset = M.powerset.filter (fun E => Disjoint L E) := by
    ext E
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm (a := E)]
  rw [hf, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun E _ => ?_
  have hn : L ∉ D.filter (fun B => ¬ Disjoint B E) := fun h => hL (mem_filter.mp h).1
  by_cases hd : Disjoint L E
  · simp only [hits, filter_insert, not_true_eq_false, hd, ite_false, ite_true]
    ring
  · simp only [hits, filter_insert, hd, not_false_eq_true, ite_true, ite_false,
      card_insert_of_notMem hn, pow_succ]
    ring

private theorem pow_lower (D : Family α) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (c : Finset α → ℝ) (r : ℝ) (hc : ∀ M : Finset α, r ≤ ∑ E ∈ M.powerset, c E)
    (M : Finset α) : r ≤ ∑ E ∈ M.powerset, c E * z ^ hits D E := by
  induction D using Finset.induction_on generalizing M with
  | empty => simpa [hits] using hc M
  | @insert L D hL ih =>
    rw [insert_step D L hL]
    calc
      r = z * r + (1 - z) * r := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih M) hz)
        (mul_le_mul_of_nonneg_left (ih (M \ L)) (sub_nonneg.mpr hz'))

private theorem damp_lower (D : Family α) (p t : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (c : Finset α → ℝ) (r : ℝ) (hc : ∀ M : Finset α, r ≤ ∑ E ∈ M.powerset, c E)
    (M : Finset α) : r ≤ ∑ E ∈ M.powerset, c E * damp D p t E := by
  let z := Real.exp (-t / D.card / p)
  have hz : z ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Nat.cast_nonneg _)) hp.le)
  have he (E : Finset α) : damp D p t E = z ^ hits D E := by
    unfold damp hit z
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact pow_lower D z (Real.exp_pos _).le hz c r hc M

end

theorem damp_pos_sum {α : Type u} [Fintype α] [DecidableEq α]
    (D : Family α) (p t : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (c : Finset α → ℝ) (hc : ∀ M : Finset α, 0 ≤ ∑ E ∈ M.powerset, c E)
    (M : Finset α) : 0 ≤ ∑ E ∈ M.powerset, c E * damp D p t E :=
  damp_lower D p t hp ht c 0 hc M

theorem damp_sum_le (D : Family α) (p t : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (c d : Finset α → ℝ)
    (h : ∀ M : Finset α, ∑ E ∈ M.powerset, c E ≤ ∑ E ∈ M.powerset, d E)
    (M : Finset α) :
    ∑ E ∈ M.powerset, c E * damp D p t E ≤ ∑ E ∈ M.powerset, d E * damp D p t E := by
  have hd := damp_pos_sum D p t hp ht (fun E => d E - c E) (fun N => by
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (h N)) M
  simpa only [sub_mul, sum_sub_distrib, sub_nonneg] using hd

omit [Fintype α] in
private theorem alternating (M : Finset α) :
    (∑ E ∈ M.powerset, (-1 : ℝ)^E.card) = if M = ∅ then 1 else 0 := by
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := M))

theorem comp_mono (D : Family α) (p a b : ℝ) (hp : 0 < p)
    (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ comp D p a ∧ comp D p a ≤ comp D p b := by
  constructor
  · apply damp_pos_sum D p a hp ha (fun E => (-1 : ℝ)^E.card)
    intro M
    rw [alternating]
    split <;> simp
  have hmin (M : Finset α) : comp D p a ≤ ∑ E ∈ M.powerset, (-1 : ℝ)^E.card * damp D p a E := by
    have hf (N : Finset α) : N.powerset.filter (· ⊆ M) = (N ∩ M).powerset := by
      ext E
      simp only [mem_filter, mem_powerset, subset_inter_iff]
    have h := damp_sum_le D p a hp ha (fun E => (-1 : ℝ)^E.card)
      (fun E => if E ⊆ M then (-1 : ℝ)^E.card else 0) (fun N => by
        rw [← sum_filter, hf, alternating, alternating]
        by_cases he : N = ∅
        · simp [he]
        · rw [ite_eq_right he]
          split <;> simp) univ
    simpa only [ite_mul, zero_mul, ← sum_filter, hf, univ_inter, comp] using h
  have hexp (E : Finset α) : damp D p a E * damp D p (b - a) E = damp D p b E := by
    unfold damp
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [mul_assoc, hexp, comp] using
    damp_lower D p (b - a) hp (sub_nonneg.mpr hab)
      (fun E => (-1 : ℝ)^E.card * damp D p a E) (comp D p a) hmin univ

omit [Fintype α] in
private theorem trunc_bound (M : Finset α) (K : ℕ) :
    |(∑ E ∈ M.powerset, (-1 : ℝ)^E.card) -
      ∑ E ∈ M.powerset with E.card ≤ K, (-1 : ℝ)^E.card| ≤
      ((M.card.choose (K + 1)) : ℝ) := by
  by_cases h : M.card ≤ K
  · rw [filter_true_of_mem (fun E hE => (card_le_card (mem_powerset.mp hE)).trans h),
      sub_self, abs_zero]
    exact Nat.cast_nonneg _
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show M.card ≠ 0 by omega)
  have hne : M ≠ ∅ := fun he => h (by simp [he])
  have hf : (range (M.card + 1)).filter (· ≤ K) = range (K + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have halt : (∑ i ∈ range (K + 1), (-1 : ℝ)^i * ((m + 1).choose i : ℝ)) =
      (-1 : ℝ)^K * (m.choose K : ℝ) := by
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := m) (m := K))
  rw [alternating, ite_eq_right hne, zero_sub, abs_neg, sum_filter,
    sum_powerset_apply_card (fun i => if i ≤ K then (-1 : ℝ)^i else 0)]
  simp only [nsmul_eq_mul', ite_mul, zero_mul, ← sum_filter]
  rw [hf, hm, Nat.succ_eq_add_one, halt, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, Nat.abs_cast, Nat.choose_succ_succ', Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem bonferroni (D : Family α) (p t : ℝ) (hp : 0 < p) (ht : 0 ≤ t) (K : ℕ) :
    |comp D p t - ∑ E ∈ (univ : Finset α).powerset with E.card ≤ K,
        (-1:ℝ)^E.card * damp D p t E| ≤
      ∑ E ∈ full α (K+1), damp D p t E := by
  let c := fun E : Finset α => (-1 : ℝ)^E.card - if E.card ≤ K then (-1 : ℝ)^E.card else 0
  let d := fun E : Finset α => if E.card = K + 1 then (1 : ℝ) else 0
  have h (M : Finset α) : |∑ E ∈ M.powerset, c E| ≤ ∑ E ∈ M.powerset, d E := by
    simpa only [c, d, sum_sub_distrib, ← sum_filter, ← powersetCard_eq_filter, sum_const,
      card_powersetCard, nsmul_eq_mul, mul_one] using trunc_bound M K
  have hi := damp_sum_le D p t hp ht c d (fun M => (le_abs_self _).trans (h M)) univ
  have lo := damp_sum_le D p t hp ht (fun E => -c E) d (fun M => by
    rw [sum_neg_distrib]
    exact (neg_le_abs _).trans (h M)) univ
  simp only [neg_mul, sum_neg_distrib] at lo
  have hb := abs_le.mpr ⟨neg_le.mp lo, hi⟩
  simpa only [c, d, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, ← sum_filter,
    full, powersetCard_eq_filter, comp] using hb


end
end SteinerTime

#print axioms SteinerTime.damp_pos_sum
#print axioms SteinerTime.damp_sum_le
#print axioms SteinerTime.comp_mono
#print axioms SteinerTime.bonferroni
#print axioms SteinerTime.damp
#print axioms SteinerTime.comp
#print axioms SteinerTime.remTime
