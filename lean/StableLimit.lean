import StableConvolution
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

open MeasureTheory

/-- Translate the two-sided starting profile and convolve it any finite number
of times with exponentials of either orientation, in any order. -/
inductive Built : (ℝ → ℝ) → Prop where
  | seed {f} (hf : Seed f) : Built f
  | shift {f} (hf : Built f) (d : ℝ) : Built (fun x => f (x+d))
  | convolve {f} (hf : Built f) (hi : Integrable f) {p : ℝ} (hp : p ≠ 0) :
      Built (smooth p f)

theorem built_sign {f : ℝ → ℝ} (hf : Built f) {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) :
    NoMinusPlusMinus (diff c h f) := by
  induction hf with
  | seed hf => exact seed_sign hf hc hh
  | @shift f _ d ih =>
    have e : diff c h (fun x => f (x+d)) = (fun x => diff c h f (x+d)) := by
      ext x
      simp only [diff, add_right_comm x h d]
    rw [e]
    intro x y z xy yz
    exact ih (add_lt_add_left xy d) (add_lt_add_left yz d)
  | @convolve f _ hi p hp ih =>
    rw [commute hi]
    exact smooth_sign (((hi.comp_add_right h).const_mul (exp (c*h))).sub hi) ih hp

theorem limit_sign {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ → ℝ} {v : ℝ → ℝ}
    (hs : ∀ᶠ i in l, NoMinusPlusMinus (u i))
    (hl : ∀ x, Tendsto (fun i => u i x) l (𝓝 (v x))) :
    NoMinusPlusMinus v := by
  intro x y z xy yz hx hy
  by_contra! hz
  have a := (hl x).eventually (gt_mem_nhds hx)
  have b := (hl y).eventually (lt_mem_nhds hy)
  have d := (hl z).eventually (gt_mem_nhds hz)
  obtain ⟨i,hi,ix,iy,iz⟩ := (hs.and (a.and (b.and d))).exists
  exact iz.not_ge (hi xy yz ix iy)

theorem approx_sign {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) :
    NoMinusPlusMinus (diff c h f) := by
  refine limit_sign (u := fun n => diff c h (u n)) (l := atTop)
    (Eventually.of_forall (fun n => built_sign (hu n) hc hh)) ?_
  intro x
  exact ((hl (x+h)).const_mul (exp (c*h))).sub (hl x)

def tilt (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := exp (c*x) * f x

theorem tilt_derivative_sign {f d : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    {c : ℝ} (hc : 0 ≤ c) (hd : ∀ x, HasDerivAt (tilt c f) (d x) x) :
    NoMinusPlusMinus d := by
  refine limit_sign (u := fun h x => h⁻¹ • (tilt c f (x+h) - tilt c f x))
    (l := 𝓝[>] 0) ?_ (fun x => (hd x).tendsto_slope_zero_right)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  have e : (fun x => h⁻¹ • (tilt c f (x+h) - tilt c f x)) =
      (fun x => (h⁻¹ * exp (c*x)) * diff c h f x) := by
    ext x
    simp only [tilt, diff, smul_eq_mul, mul_add, exp_add]
    ring
  rw [e]
  exact reweight (fun x => mul_pos (inv_pos.mpr hpos) (exp_pos _)) (approx_sign hu hl hc hpos)


end StableModes

#print axioms StableModes.Built
#print axioms StableModes.built_sign
#print axioms StableModes.limit_sign
#print axioms StableModes.approx_sign
#print axioms StableModes.tilt
#print axioms StableModes.tilt_derivative_sign
