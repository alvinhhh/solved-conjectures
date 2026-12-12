import PowerNew
import PowerSlack

namespace RationalPower.Balance

private lemma reserve_steps (f δ : ℕ → ℝ) {s X : ℕ} (hx : s ≤ X)
    (h : ∀ j ∈ Finset.Ico s X, f (j + 1) ≤ f j + δ j) :
    f X ≤ f s + isum s X δ := by
  induction X, hx using Nat.le_induction with
  | base => simp [isum]
  | succ X hx ih =>
    have hprev := ih fun j hj => by
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
      exact h j (Finset.mem_Ico.mpr ⟨hl, by omega⟩)
    rw [show isum s (X + 1) δ = isum s X δ + δ X from Finset.sum_Ico_succ_top hx δ,
      ← add_assoc]
    exact (h X (Finset.mem_Ico.mpr ⟨hx, Nat.lt_succ_self _⟩)).trans
      (add_le_add_left hprev _)

private lemma old_gap {φ s X y Y : ℝ} (hp : 1 < φ) (hd : 0 ≤ d φ)
    (hs : 0 ≤ s) (hy : 0 ≤ y) (hY : 0 ≤ Y) (hx : s ≤ X) (hold : Y + y ≤ s) :
    J φ X Y ≤ R φ s y := by
  have hk : 0 ≤ kappa φ := by unfold kappa; linarith only [hp]
  have hdiff : 0 ≤ φ * (X + s) - kappa φ * Y := by
    have h := mul_le_mul_of_nonneg_left (show 2 * Y ≤ X + s by linarith only [hx, hold, hy])
      (show 0 ≤ φ by linarith only [hp])
    unfold kappa
    linarith only [h, mul_le_mul_of_nonneg_right hp.le hY]
  have heq : J φ s Y - J φ X Y = d φ * (X - s) * (φ * (X + s) - kappa φ * Y) := by
    unfold J
    ring
  calc
    J φ X Y ≤ J φ s Y := by
      apply sub_nonneg.mp
      rw [heq]
      exact mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hx)) hdiff
    _ ≤ L φ s y := by
      unfold J L
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd hs)
      have h := mul_le_mul_of_nonneg_left hold hk
      unfold kappa at h ⊢
      linarith only [h]
    _ ≤ R φ s y := le_max_right _ _

theorem transfer {φ : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1) {s X y Y : ℕ}
    (hs : s = 0 ∨ 2 ≤ s) (hx : s ≤ X) (hy : y ≤ Y) (hcase : Y + y ≤ s ∨ s + y ≤ X)
    (δ : ℕ → ℝ) (hsl : ∀ j ∈ Finset.Ico s X, SlackData φ s Y j (δ j)) :
    B φ X Y ≤ R φ s y + isum s X δ := by
  have hu := (golden_bounds hp he).2
  have hd : 0 ≤ d φ := by unfold d; linarith only [hu]
  have h := fun j (hj : j ∈ Finset.Ico s X) =>
    slack hp he (Finset.mem_Ico.mp hj).1 (hsl j hj)
  unfold B
  apply max_le
  · have hR : R φ s Y ≤ R φ s y := by
      unfold R L
      apply max_le_max_left
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd (Nat.cast_nonneg s))
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy)
        (show 0 ≤ kappa φ by unfold kappa; linarith only [hp])) _
    have ht := reserve_steps (fun j => R φ j Y) δ hx (fun j hj => (h j hj).2.2.2)
    exact ht.trans (add_le_add_left hR _)
  · rcases hcase with hold | hnew
    · have hδ : 0 ≤ isum s X δ := by
        apply Finset.sum_nonneg
        intro j hj
        exact le_trans (show 0 ≤ 13 / 250 * mid j by unfold mid; positivity) (h j hj).1
      have ho := old_gap hp hd (Nat.cast_nonneg s) (Nat.cast_nonneg y) (Nat.cast_nonneg Y)
        (Nat.cast_le.mpr hx) (by exact_mod_cast hold)
      exact (min_le_left _ _).trans (ho.trans (le_add_of_nonneg_right hδ))
    · exact (min_le_right _ _).trans (new_transfer hp he hs hnew δ
        (fun j hj => (h j hj).1) (fun j hj => (h j hj).2.1) (fun j hj => (h j hj).2.2.1))

end RationalPower.Balance
