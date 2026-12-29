import PowersDensity
import PowersAverage

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw
open Real

/-- If the nearer endpoint is higher than the intermediate point, its
height is at most the square of the intermediate value divided by the
height of the far endpoint. Both orientations are allowed. -/
private theorem near_estimate {f : ℝ → ℝ} (hl : LC f)
    {x s t : ℝ} (hs : (x < s ∧ s < t ∧ s-x ≤ t-s) ∨ (t < s ∧ s < x ∧ x-s ≤ s-t))
    (px : 0 < f x) (pt : 0 < f t) (hx : f s < f x) :
    f x * f t ≤ f s * f s := by
  have mid : 0 < f s ∧ log (f x) + log (f t) ≤ log (f s) + log (f s) := by
    rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩
    · obtain ⟨ps,l⟩ := hl x s t a b px pt
      have h := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (log_lt_log ps hx).le)
      refine ⟨ps, le_of_mul_le_mul_left ?_ (sub_pos.mpr a)⟩
      linarith only [l,h]
    · obtain ⟨ps,l⟩ := hl t s x a b pt px
      have h := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (log_lt_log ps hx).le)
      refine ⟨ps, le_of_mul_le_mul_left ?_ (sub_pos.mpr b)⟩
      linarith only [l,h]
  apply (log_le_log_iff (mul_pos px pt) (mul_pos mid.1 mid.1)).mp
  rw [log_mul px.ne' pt.ne', log_mul mid.1.ne' mid.1.ne']
  exact mid.2

private theorem anchored_bound {f : ℝ → ℝ} (hl : LC f)
    {x s t h D m : ℝ} (hh : 0 < h) (hd : 0 < D) (hm : 0 < m)
    (hs : (x < s ∧ s < t ∧ s-x ≤ t-s) ∨ (t < s ∧ s < x ∧ x-s ≤ s-t))
    (low : m*h ≤ f t) (high : f s ≤ h/D) :
    f x ≤ max (1/D) ((1/D)^2/m) * h := by
  rcases le_or_gt (f x) (h/D) with bound|large
  · calc
      f x ≤ (1/D)*h := by rw [one_div, inv_mul_eq_div]; exact bound
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
  have px : 0 < f x := (div_pos hh hd).trans large
  have pt := (mul_pos hm hh).trans_le low
  have est := near_estimate hl hs px pt (high.trans_lt large)
  have ps : 0 < f s := by
    rcases hs with ⟨a,b,-⟩|⟨a,b,-⟩
    · exact (hl _ _ _ a b px pt).1
    · exact (hl _ _ _ a b pt px).1
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (1/D) _) hh.le)
  apply le_of_mul_le_mul_right _ (mul_pos hm hh)
  calc
    f x * (m*h) ≤ f x * f t := mul_le_mul_of_nonneg_left low px.le
    _ ≤ f s * f s := est
    _ ≤ h/D * (h/D) := mul_self_le_mul_self ps.le high
    _ = (1/D)^2/m*h*(m*h) := by field_simp

/-- Two separated intervals of positive mass prevent concentration at
any scale. Use a far interval to find a large window and a strip closer
to the point in question to find a small one. -/
theorem linear_windows {H : ℝ → ℝ} (hm : Monotone H)
    (hl : ∀ x, 0 ≤ H x) (hu : ∀ x, H x ≤ 1)
    (hs : Separated H) (hc : LogWindows H) :
    ∃ C : ℝ, ∀ x h : ℝ, 0 < h → window H h x ≤ C*h := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,ha,hc'⟩ := hs
  obtain ⟨u,hu',left⟩ := substantial_window hm hab ha
  obtain ⟨v,hv',right⟩ := substantial_window hm hcd hc'
  let D := (c-b)/8
  let m := min u v
  have hd : 0 < D := by unfold D; linarith
  have hp : 0 < m := lt_min hu' hv'
  let K := max (1/D) ((1/D)^2/m)
  refine ⟨max 1 K, ?_⟩
  intro x h hh
  rcases le_total 1 h with h1|h1
  · exact (sub_le_self _ (hl x)).trans ((hu _).trans (h1.trans
      (le_mul_of_one_le_left hh.le (le_max_left _ _))))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 K) hh.le)
  rcases le_total x ((b+c)/2) with hx|hx
  · obtain ⟨t,ht,_,ht'⟩ := right h hh h1
    obtain ⟨s,h1,h2,small⟩ := small_window hl hu
      (show x+D < x+2*D by linarith) hh
    rw [show x+2*D-(x+D) = D by ring] at small
    refine anchored_bound (t:=t) (hc h hh) hh hd hp ?_ ?_ small
    · left
      dsimp [D] at *
      exact ⟨by linarith,by linarith,by linarith⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le).trans ht'
  · obtain ⟨t,_,ht,ht'⟩ := left h hh h1
    obtain ⟨s,h1,h2,small⟩ := small_window hl hu
      (show x-2*D < x-D by linarith) hh
    rw [show x-D-(x-2*D) = D by ring] at small
    refine anchored_bound (t:=t) (hc h hh) hh hd hp ?_ ?_ small
    · right
      dsimp [D] at *
      exact ⟨by linarith,by linarith,by linarith⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le).trans ht'

end PowerLaw
