import ScaleBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.BigOperators

/-!
# Shapley–Shubik power for real weights

Ceiling each scaled weight preserves winning coalitions, including ties.
There are finitely many losing coalitions, so one sufficiently large scale
preserves them all. The individual bound then has a bounded rounding error
at arbitrarily large scales.
-/

namespace VoteScale
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- The uniform average of the pivot indicator over all labelled permutations. -/
noncomputable def realIndex (w : α → ℝ) (T : ℝ) (i : α) : ℝ :=
  (GLT.orderMean i (fun S => if T ≤ (∑ j ∈ S, w j) + w i ∧ (∑ j ∈ S, w j) < T
    then 1 else 0) : ℚ)

private theorem index_transfer (w : α → ℝ) (T : ℝ) (u : α → ℕ) (q : ℕ)
    (he : ∀ S : Finset α, q ≤ ∑ j ∈ S, u j ↔ T ≤ ∑ j ∈ S, w j) (i : α) :
    realIndex w T i = (index u q i : ℝ) := by
  unfold realIndex index
  rw [GLT.order_mean, GLT.order_mean]
  congr 1
  apply sum_congr rfl
  intro S hS
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  have ha := he (insert i S)
  rw [sum_insert hi, sum_insert hi, add_comm (u i), add_comm (w i)] at ha
  simp only [ha, ← not_le, he S]

/-- An arbitrarily large positive scale preserves the game on every coalition
and hence preserves every voter's exact permutation probability. -/
theorem real_rounding (w : α → ℝ) (T M : ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ L : ℝ, M < L ∧ 0 < L ∧
      (∀ S : Finset α, ⌈L*T⌉₊ ≤ ∑ j ∈ S, ⌈L*w j⌉₊ ↔ T ≤ ∑ j ∈ S, w j) ∧
      ∀ i, realIndex w T i = (index (fun j => ⌈L*w j⌉₊) ⌈L*T⌉₊ i : ℝ) := by
  let cost := fun S : Finset α => (S.card : ℝ) / (T - ∑ j ∈ S, w j)
  obtain ⟨A, _, hA⟩ := exists_max_image (univ : Finset α).powerset cost
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨L, hL⟩ := exists_gt (max (max M 0) (cost A))
  obtain ⟨hm, hc⟩ := max_lt_iff.mp hL
  obtain ⟨hM, hp⟩ := max_lt_iff.mp hm
  have he : ∀ S : Finset α, ⌈L*T⌉₊ ≤ ∑ j ∈ S, ⌈L*w j⌉₊ ↔ T ≤ ∑ j ∈ S, w j := by
    intro S
    rw [Nat.ceil_le, Nat.cast_sum]
    constructor
    · intro h
      by_contra! hs
      have hcost : (S.card : ℝ) / (T - ∑ j ∈ S, w j) < L :=
        (hA S (mem_powerset.mpr (subset_univ _))).trans_lt hc
      have hgap := (div_lt_iff₀ (sub_pos.mpr hs)).mp hcost
      have hub : L*T ≤ L * (∑ j ∈ S, w j) + S.card := by
        calc
          _ ≤ ∑ j ∈ S, (⌈L*w j⌉₊ : ℝ) := h
          _ ≤ ∑ j ∈ S, (L*w j + 1) := sum_le_sum fun j _ =>
            (Nat.ceil_lt_add_one (mul_nonneg hp.le (hw j))).le
          _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      linarith only [hub, hgap]
    · intro h
      refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun j _ => Nat.le_ceil _
  exact ⟨L, hM, hp, he, index_transfer w T _ _ he⟩

/-- The cap is computed in the real game. Only the pivotal big voter's
weight and the cap enter the numerator, with no discretization term. -/
theorem real_individual (w : α → ℝ) (d T : ℝ) (i : α)
    (hw : ∀ j, 0 ≤ w j) (hd : 0 < d) (hi : d ≤ w i) :
    (∑ j, min (w j) d) * realIndex w T i ≤ w i + d := by
  by_contra! h
  obtain ⟨L, hL, hp, _, he⟩ := real_rounding w T
    (1 / ((∑ j, min (w j) d) * realIndex w T i - (w i + d))) hw
  have hgap := (div_lt_iff₀ (sub_pos.mpr h)).mp hL
  let u := fun j => ⌈L*w j⌉₊
  let D := ⌈L*d⌉₊
  let q := ⌈L*T⌉₊
  have hD : 0 < D := Nat.ceil_pos.mpr (mul_pos hp hd)
  have hui : D ≤ u i := Nat.ceil_mono (mul_le_mul_of_nonneg_left hi hp.le)
  have hb : (capped u D : ℝ) * (index u q i : ℝ) ≤ (u i : ℝ) - 1 + D := by
    exact_mod_cast individual u D q i hD hui
  have hl : L * (∑ j, min (w j) d) ≤ (capped u D : ℝ) := by
    rw [capped, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro j _
    rw [Nat.cast_min]
    exact le_min
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le).trans (Nat.le_ceil _))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans (Nat.le_ceil _))
  have hn : 0 ≤ (index u q i : ℝ) := by exact_mod_cast index_nonneg u q i
  have hu : (u i : ℝ) < L*w i + 1 := Nat.ceil_lt_add_one (mul_nonneg hp.le (hw i))
  have hd' : (D : ℝ) < L*d + 1 := Nat.ceil_lt_add_one (mul_pos hp hd).le
  rw [he i] at hgap
  change 1 < L * ((∑ j, min (w j) d) * (index u q i : ℝ) - (w i + d)) at hgap
  linarith only [hgap, hu, hd', (mul_le_mul_of_nonneg_right hl hn).trans hb]

/-- A valid quota yields total power one, with no restriction on how many
coalitions meet the quota exactly. -/
theorem real_efficient (w : α → ℝ) (T : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : 0 < T) (hu : T ≤ ∑ i, w i) :
    (∑ i, realIndex w T i) = 1 := by
  obtain ⟨L, _, hp, he, hi⟩ := real_rounding w T 0 hw
  have h := efficient (fun j => ⌈L*w j⌉₊) ⌈L*T⌉₊ (Nat.ceil_pos.mpr (mul_pos hp ht))
    ((he univ).mpr hu)
  rw [sum_congr rfl (fun i _ => hi i), ← Rat.cast_sum, h, Rat.cast_one]

private theorem real_index_nonneg (w : α → ℝ) (T : ℝ) (i : α) :
    0 ≤ realIndex w T i := by
  unfold realIndex GLT.orderMean
  apply Rat.cast_nonneg.mpr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro l _
  dsimp only
  split
  · exact zero_le_one
  · exact le_rfl

private theorem combine_bounds (B S R p : ℝ)
    (hD : 0 < S+R) (hW : 0 < S+B) (hle : R ≤ B)
    (hp : p ≤ 1) (hc : (S+R)*p ≤ B+R) :
    p ≤ min 1 ((B+R)/(S+R)) ∧ min 1 ((B+R)/(S+R)) ≤ 2*B/(S+B) := by
  refine ⟨le_min hp ((le_div_iff₀ hD).mpr (by rwa [mul_comm])), ?_⟩
  rcases le_total S B with h | h
  · exact (min_le_left _ _).trans ((le_div_iff₀ hW).mpr (by linarith))
  · refine (min_le_right _ _).trans ((div_le_div_iff₀ hD hW).mpr ?_)
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h)]

/-- For a real separator d, the two classes may tie at d. The first upper
bound uses the total after capping, the last uses the original total. -/
theorem real_ordered_weights (w : α → ℝ) (G : Finset α) (d T : ℝ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hG : ∀ i ∈ G, d ≤ w i) (hs : ∀ i ∉ G, w i ≤ d)
    (ht : 0 < T) (hu : T ≤ ∑ i, w i) :
    (∑ i ∈ G, realIndex w T i) ≤
      min 1 (((∑ i ∈ G, w i) + G.card*d) / ((∑ i ∈ Gᶜ, w i) + G.card*d)) ∧
    min 1 (((∑ i ∈ G, w i) + G.card*d) / ((∑ i ∈ Gᶜ, w i) + G.card*d)) ≤
      2 * (∑ i ∈ G, w i) / (∑ i, w i) := by
  have hn : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hcap : (∑ i, min (w i) d) = (∑ i ∈ Gᶜ, w i) + G.card*d := by
    rw [← sum_add_sum_compl G (fun i => min (w i) d), add_comm]
    congr 1
    · exact sum_congr rfl fun i hi => min_eq_left (hs i (mem_compl.mp hi))
    · rw [sum_congr rfl (fun i hi => min_eq_right (hG i hi)), sum_const, nsmul_eq_mul]
  have hne : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hu
    exact ht.not_ge hu
  have hD : 0 < (∑ i ∈ Gᶜ, w i) + G.card*d := by
    rw [← hcap]
    exact sum_pos (fun i _ => lt_min (hw i) hd) hne
  have hW : (∑ i, w i) = (∑ i ∈ Gᶜ, w i) + (∑ i ∈ G, w i) := by
    rw [add_comm, sum_add_sum_compl]
  have htotal := ht.trans_le hu
  rw [hW] at htotal ⊢
  apply combine_bounds _ _ _ _
    hD htotal
  · simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hG
  · have hrest : 0 ≤ ∑ i ∈ Gᶜ, realIndex w T i :=
      sum_nonneg fun i _ => real_index_nonneg w T i
    exact (le_add_of_nonneg_right hrest).trans_eq
      ((sum_add_sum_compl G _).trans (real_efficient w T hn ht hu))
  · rw [← hcap, mul_sum]
    calc
      _ ≤ ∑ i ∈ G, (w i + d) := sum_le_sum fun i hi =>
        real_individual w d T i hn hd (hG i hi)
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]

/-- Unequal small voters in [s,2s), big voters at least 2s. Both the scale
and the quota are real and need not be commensurable with any weight. -/
theorem real_unequal_units (w : α → ℝ) (G : Finset α) (s T : ℝ) (hs : 0 < s)
    (hG : ∀ i ∈ G, 2*s ≤ w i) (hsmall : ∀ i ∉ G, s ≤ w i ∧ w i < 2*s)
    (ht : 0 < T) (hu : T ≤ ∑ i, w i) :
    (∑ i ∈ G, realIndex w T i) ≤ 2 * (∑ i ∈ G, w i) / (∑ i, w i) := by
  have hd : 0 < 2*s := by positivity
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases hi : i ∈ G
    · exact hd.trans_le (hG i hi)
    · exact hs.trans_le (hsmall i hi).1
  obtain ⟨h₁, h₂⟩ := real_ordered_weights w G (2*s) T hw hd hG
    (fun i hi => (hsmall i hi).2.le) ht hu
  exact h₁.trans h₂

/-- No smaller real constant works, even at a prescribed real scale s.
One voter has weight ks and is pivotal in every order. -/
theorem real_sharp_family (c : ℝ) (hc : c < 2) (s : ℝ) (hs : 0 < s) :
    ∃ (k : ℕ) (i : Fin k) (w : Fin k → ℝ), 2 ≤ k ∧
      w i = k*s ∧ (∀ j, j ≠ i → w j = s) ∧
      (∑ j, w j) = (2*(k:ℝ)-1)*s ∧ realIndex w (k*s) i = 1 ∧
      c * w i / (∑ j, w j) < realIndex w (k*s) i := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (1 / (2-c)))
  obtain ⟨hk₁, hk₂⟩ := max_lt_iff.mp hk
  have hk' : 1 < k := by exact_mod_cast hk₁
  let i : Fin k := ⟨0, by omega⟩
  let w : Fin k → ℝ := fun j => if j = i then k*s else s
  have hi : w i = k*s := ite_eq_left rfl
  have hj : ∀ j, j ≠ i → w j = s := fun j h => ite_eq_right h
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    unfold w
    split <;> positivity
  have hsum : (∑ j ∈ univ.erase i, w j) = ((k:ℝ)-1)*s := by
    rw [sum_congr rfl (fun j h => hj j (mem_erase.mp h).1), sum_const, nsmul_eq_mul,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub hk'.le,
      Nat.cast_one]
  have htot : (∑ j, w j) = (2*(k:ℝ)-1)*s := by
    rw [← sum_erase_add _ _ (mem_univ i), hsum, hi]
    ring
  have hp : realIndex w (k*s) i = 1 := by
    obtain ⟨L, _, _, he, heq⟩ := real_rounding w (k*s) 0 hw
    have hlo : (∑ j ∈ univ.erase i, ⌈L*w j⌉₊) < ⌈L*(k*s)⌉₊ := by
      rw [← not_le, he, hsum]
      linarith only [hs]
    have hhi : ⌈L*(k*s)⌉₊ ≤ ⌈L*w i⌉₊ := by rw [hi]
    rw [heq i, index, dictator _ _ i hlo hhi, Rat.cast_one]
  refine ⟨k, i, w, hk', hi, hj, htot, hp, ?_⟩
  have hd : 0 < 2*(k:ℝ)-1 := by linarith only [hk₁]
  have hck : c*k < 2*(k:ℝ)-1 := by
    linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp hk₂]
  rw [hi, htot, hp, div_lt_iff₀ (mul_pos hd hs), one_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hck hs

#print axioms real_rounding
#print axioms real_individual
#print axioms real_efficient
#print axioms real_ordered_weights
#print axioms real_unequal_units
#print axioms real_sharp_family
end VoteScale
