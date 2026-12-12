import MixtureCutoff
import MixtureUniform

/-! With lower mass p the two uniform intervals from the example
give exactly the range [0,7/13] together with the isolated endpoint 1. -/
set_option autoImplicit false
noncomputable section
namespace DisjointMixture
open MeasureTheory Set

def exampleLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • unitLaw 1 + ENNReal.ofReal (1-p) • unitLaw 3

private theorem example_split : Split (unitLaw 1) (unitLaw 3) 2 := by
  refine ⟨by norm_num, ?_, ?_, unit_integrable _, unit_DGMRL (by norm_num)⟩
  · filter_upwards [unit_ae 1] with u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · filter_upwards [unit_ae 3] with u hu
    linarith [hu.1]

private theorem example_mass {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 2) :
    (unitLaw 1).real (Ioc x y) = max 1 y - max 1 x := by
  rw [← S_diff _ hxy, unit_S (by linarith : x ≤ 1+1), unit_S (by linarith : y ≤ 1+1)]
  ring

private theorem example_lip {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 2) :
    (unitLaw 1).real (Ioc x y) ≤ y-x := by
  rw [example_mass hxy hy]
  rcases le_total y 1 with he|he
  · rw [max_eq_left he, max_eq_left (hxy.trans he)]
    linarith
  · rw [max_eq_right he]
    exact sub_le_sub_left (le_max_right 1 x) y

private theorem example_chords : Chords (unitLaw 1) 2 := by
  intro x y _ hxy hy
  rw [unit_S (show y ≤ (1:ℝ)+1 by linarith)]
  rcases le_total y 1 with he|he
  · rw [example_mass hxy.le hy, max_eq_left he, max_eq_left (hxy.le.trans he)]
    linarith
  · rw [max_eq_right he, show (1:ℝ)+1=2 by norm_num, mul_comm (y-x)]
    exact mul_le_mul_of_nonneg_left (example_lip hxy.le hy) (sub_nonneg.mpr hy)

theorem example_odds {t : ℝ} (ht : 0 < t) :
    DGMRL (mixture (unitLaw 1) (unitLaw 3) t) ↔ t ≤ 7/6 := by
  rw [cutoff_iff example_split example_chords ht, unit_average]
  constructor
  · intro h
    have e := h 1 2 (by norm_num) (by norm_num) le_rfl
    rw [example_mass (by norm_num) le_rfl] at e
    norm_num at e
    linarith
  · intro h x y _ hxy hy
    have h0 : (0:ℝ) < 3+1/2-2 := by norm_num
    calc
      _ ≤ t*2*(3+1/2-2)*(y-x) := mul_le_mul_of_nonneg_left
        (example_lip hxy.le hy) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy.le)

private theorem example_eq {p : ℝ} (hp : p < 1) :
    exampleLaw p = mixture (unitLaw 1) (unitLaw 3) (p/(1-p)) := by
  have hn : 0 < 1-p := sub_pos.mpr hp
  have he : 1 + p/(1-p) = 1/(1-p) := by field_simp; ring
  unfold exampleLaw mixture
  rw [he, show p/(1-p)/(1/(1-p)) = p by field_simp,
      show 1/(1/(1-p)) = 1-p by field_simp]

theorem example_cutoff {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    DGMRL (exampleLaw p) ↔ p ≤ 7/13 ∨ p = 1 := by
  rcases hp.eq_or_lt with rfl|h
  · simpa [exampleLaw, show (0:ℝ) ≤ 7/13 by norm_num] using unit_DGMRL (show (0:ℝ) ≤ 3 by norm_num)
  rcases hp1.eq_or_lt with rfl|h1
  · simpa [exampleLaw] using unit_DGMRL (show (0:ℝ) ≤ 1 by norm_num)
  have hn := sub_pos.mpr h1
  rw [example_eq h1, example_odds (div_pos h hn), div_le_iff₀ hn, or_iff_left h1.ne]
  constructor <;> intro he <;> linarith

#print axioms example_odds
#print axioms example_cutoff
end DisjointMixture
