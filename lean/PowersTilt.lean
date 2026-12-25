import PowersSlide
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

/-- Every open interval contains an eligible, nonzero exponent. -/
def Tests (E : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ r ∈ E, r ≠ 0 ∧ a < r ∧ r < b

theorem rational_tests : Tests (Set.range ((↑) : ℚ → ℝ)) := by
  intro a b h
  obtain ⟨p, hp, bp⟩ := exists_rat_btwn h
  by_cases e : (p : ℝ) = 0
  · obtain ⟨q, hq, bq⟩ := exists_rat_btwn bp
    exact ⟨q, ⟨q, rfl⟩, ne_of_gt (e ▸ hq), hp.trans hq, bq⟩
  exact ⟨p, ⟨p, rfl⟩, e, hp, bp⟩

theorem all_tests : Tests univ := by
  intro a b h
  obtain ⟨r, _, u⟩ := rational_tests a b h
  exact ⟨r, mem_univ _, u⟩

private theorem log_tilt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r x y : ℝ) :
    a * exp (r*y) ≤ b * exp (r*x) ↔ log a + r*y ≤ log b + r*x := by
  rw [← log_le_log_iff (mul_pos ha (exp_pos _)) (mul_pos hb (exp_pos _)),
    log_mul ha.ne' (exp_pos _).ne', log_mul hb.ne' (exp_pos _).ne', log_exp, log_exp]

theorem powers_windows {H : ℝ → ℝ} {E : Set ℝ} (hH : Monotone H)
    (he : Tests E) (hp : Powers H E) : LogWindows H := by
  intro h hh x y z xy yz hx hz
  have t (r : ℝ) (er : r ∈ E) (nr : r ≠ 0) :
      window H h x * exp (r*y) ≤ window H h y * exp (r*x) ∨
      window H h z * exp (r*y) ≤ window H h y * exp (r*z) := by
    exact (sliding nr hh (hp r er nr) x y z xy yz).imp
      (tilt_chord nr hh H x y).mp (tilt_chord nr hh H z y).mp
  have hy : 0 < window H h y := by
    obtain ⟨r, er, nr, _, _⟩ := he 1 2 (by norm_num)
    by_contra! bad
    have hzero : window H h y = 0 := le_antisymm bad
      (sub_nonneg.mpr (hH (by linarith : y ≤ y+h)))
    rcases t r er nr with w|w
    · rw [hzero, zero_mul] at w
      exact (mul_pos hx (exp_pos _)).not_ge w
    · rw [hzero, zero_mul] at w
      exact (mul_pos hz (exp_pos _)).not_ge w
  refine ⟨hy, ?_⟩
  by_contra! bad
  have h1 := sub_pos.mpr xy
  have h2 := sub_pos.mpr yz
  have gap : (log (window H h y)-log (window H h x))/(y-x) <
      (log (window H h z)-log (window H h y))/(z-y) :=
    (div_lt_div_iff₀ h1 h2).mpr (by linarith)
  obtain ⟨r, er, nr, ar, rb⟩ := he _ _ gap
  have ar' := (div_lt_iff₀ h1).mp ar
  have rb' := (lt_div_iff₀ h2).mp rb
  rcases t r er nr with w|w
  · linarith [(log_tilt hx hy r x y).mp w]
  · linarith [(log_tilt hz hy r z y).mp w]

theorem windows_sliding {H : ℝ → ℝ} (hH : Monotone H) (hl : LogWindows H)
    {r h : ℝ} (hr : r ≠ 0) (hh : 0 < h) :
    NoDip (fun t => chord (axis r) H t (t+h)) := by
  intro x y z xy yz
  dsimp only
  rw [tilt_chord hr hh, tilt_chord hr hh]
  have ny : 0 ≤ window H h y := sub_nonneg.mpr (hH (by linarith : y ≤ y+h))
  rcases le_or_gt (window H h x) 0 with hx|hx
  · exact Or.inl ((mul_nonpos_of_nonpos_of_nonneg hx (exp_pos _).le).trans
      (mul_nonneg ny (exp_pos _).le))
  rcases le_or_gt (window H h z) 0 with hz|hz
  · exact Or.inr ((mul_nonpos_of_nonpos_of_nonneg hz (exp_pos _).le).trans
      (mul_nonneg ny (exp_pos _).le))
  obtain ⟨hy, l⟩ := hl h hh x y z xy yz hx hz
  rw [log_tilt hx hy, log_tilt hz hy]
  by_contra! w
  have a := mul_lt_mul_of_pos_left w.1 (sub_pos.mpr yz)
  have b := mul_lt_mul_of_pos_left w.2 (sub_pos.mpr xy)
  linarith


end PowerLaw

#print axioms PowerLaw.Tests
#print axioms PowerLaw.rational_tests
#print axioms PowerLaw.all_tests
#print axioms PowerLaw.powers_windows
#print axioms PowerLaw.windows_sliding
