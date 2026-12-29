import WalkLazy

/-! A finite Green identity, with the terminal expectation retained. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {F : Graph α} {x y : α}

lemma Seven.step_mean (h : F.Seven) (hc : F.Connected)
    (hx : x ∈ F.V) (hy : y ∈ F.V) :
    F.step7 (fun z => F.mean z y) x =
      F.mean x y - 1/2 + (if x = y then (F.V.card:ℝ)/2 else 0) := by
  have e := lap_mean hc hy hx
  rw [lap,sum_sub_distrib,sum_const,nsmul_eq_mul,← D,h x hx,h.volume,
    Nat.cast_mul,Nat.cast_ofNat] at e
  unfold step7
  split_ifs at * <;> linarith only [e]

lemma Seven.expect_mean_step (h : F.Seven) (hc : F.Connected)
    (hx : x ∈ F.V) (hy : y ∈ F.V) (k : ℕ) :
    F.expect7 (k+1) x (fun z => F.mean z y) =
      F.expect7 k x (fun z => F.mean z y) - 1/2 + F.lazy7 k x y * ((F.V.card:ℝ)/2) := by
  rw [expect7_succ]
  calc
    _ = ∑ z ∈ F.V, (F.lazy7 k x z * F.mean z y - F.lazy7 k x z * (1/2) +
        (if z = y then F.lazy7 k x z * ((F.V.card:ℝ)/2) else 0)) := by
      apply sum_congr rfl
      intro z hz
      rw [h.step_mean hc hz hy]
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,h.lazy7_mass hx]
      simp [hy,expect7]

theorem Seven.expect_mean (h : F.Seven) (hc : F.Connected)
    (hx : x ∈ F.V) (hy : y ∈ F.V) (k : ℕ) :
    F.expect7 k x (fun z => F.mean z y) =
      F.mean x y - (k:ℝ)/2 + (F.V.card:ℝ)/2 * F.visits7 k x y := by
  induction k with
  | zero => simp [expect7_zero hx,visits7]
  | succ k ih =>
    rw [h.expect_mean_step hc hx hy,ih,visits7,visits7,sum_range_succ,Nat.cast_succ]
    ring

theorem Seven.finite_green (h : F.Seven) (hc : F.Connected)
    (hx : x ∈ F.V) (hy : y ∈ F.V) (k : ℕ) :
    F.mean x y = (F.V.card:ℝ)/2 * (F.visits7 k y y - F.visits7 k x y) +
      (F.expect7 k x (fun z => F.mean z y) - F.expect7 k y (fun z => F.mean z y)) := by
  have hz : F.mean y y = 0 := (mean_hits hc y hy).1
  rw [h.expect_mean hc hx hy, h.expect_mean hc hy hy,hz]
  ring

end WalkExtrema.Graph
