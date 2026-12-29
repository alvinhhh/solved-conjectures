import WalkGreen

/-! Control the terminal expectation by centering the hitting times. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {F : Graph α} {x y : α} {k : ℕ} {M ε : ℝ}

def distance7 (F : Graph α) (k : ℕ) (x y : α) : ℝ :=
  ∑ z ∈ F.V, |F.lazy7 k x z - F.lazy7 k y z|

lemma Seven.expect_shift (h : F.Seven) (hx : x ∈ F.V)
    (k : ℕ) (f : α → ℝ) (r : ℝ) :
    F.expect7 k x (fun z => f z - r) = F.expect7 k x f - r := by
  simp only [expect7,mul_sub,sum_sub_distrib,← sum_mul,h.lazy7_mass hx,one_mul]

lemma Seven.terminal (h : F.Seven) (hc : F.Connected) (hx : x ∈ F.V) (hy : y ∈ F.V)
    (hu : F.Within F.mean M) (hd : F.distance7 k x y ≤ ε) :
    |F.expect7 k x (fun z => F.mean z y) - F.expect7 k y (fun z => F.mean z y)| ≤
      ε * (M/2) := by
  let f := fun z => F.mean z y
  have hM : 0 ≤ M := (hc.mean_nonneg hx hy).trans (hu x hx y hy)
  have hshift : F.expect7 k x f - F.expect7 k y f =
      ∑ z ∈ F.V, (F.lazy7 k x z - F.lazy7 k y z) * (f z - M/2) := by
    calc
      _ = F.expect7 k x (fun z => f z - M/2) - F.expect7 k y (fun z => f z - M/2) := by
        rw [h.expect_shift hx,h.expect_shift hy]
        ring
      _ = _ := by simp only [expect7,sub_mul,sum_sub_distrib]
  change |F.expect7 k x f - F.expect7 k y f| ≤ _
  rw [hshift]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (show 0 ≤ M/2 by positivity))
  rw [distance7,sum_mul]
  apply sum_le_sum
  intro z hz
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold f
  exact abs_le.mpr ⟨by linarith only [hc.mean_nonneg hz hy],by linarith only [hu z hz y hy]⟩

theorem Seven.green_error (h : F.Seven) (hc : F.Connected) (hx : x ∈ F.V) (hy : y ∈ F.V)
    (hu : F.Within F.mean M) (hd : F.distance7 k x y ≤ ε) :
    |F.mean x y - (F.V.card:ℝ)/2 * (F.visits7 k y y - F.visits7 k x y)| ≤ ε * (M/2) := by
  rw [h.finite_green hc hx hy k,add_sub_cancel_left]
  exact h.terminal hc hx hy hu hd

end WalkExtrema.Graph
