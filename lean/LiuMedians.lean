import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Jian Liu, Advances in Inequalities and Applications 2023:1, Conjecture 5. -/
noncomputable section
namespace Liu

open Real

private def r : ℝ := √2
private def s : ℝ := √5
private def k : ℝ := (r + 5*s)/(1+r)
private def d : ℝ := (3*k + 9*s)/2
private def δ : ℝ := 3*(5*s-k)-d

private lemma r2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
private lemma s2 : s^2 = 5 := Real.sq_sqrt (by norm_num)
private lemma rp : 0 < r := Real.sqrt_pos.2 (by norm_num)
private lemma sp : 0 < s := Real.sqrt_pos.2 (by norm_num)
private lemma rb : 141421/100000 < r ∧ r < 141422/100000 := by
  constructor
  · by_contra! h
    nlinarith [r2, rp]
  · nlinarith [r2, rp]

private lemma sb : 223606/100000 < s ∧ s < 223607/100000 := by
  constructor
  · by_contra! h
    nlinarith [s2, sp]
  · nlinarith [s2, sp]

private lemma kb : 52168/10000 < k ∧ k < 52169/10000 := by
  unfold k
  have h : 0 < 1+r := by linarith [rp]
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith [rb.1, rb.2, sb.1, sb.2]

private lemma db : 0 < δ ∧ δ < 1/300 := by
  unfold δ d
  constructor <;> linarith [kb.1, kb.2, sb.1, sb.2]

private def H (x a : ℝ) := (1 - (x/(x+a))^2)/(2*a)

private lemma cubic (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    x^3 - a^3 - 3*a/2*(x^2-a^2) = (x^2-a^2)^2 * H x a := by
  have h : 0 < x + a := by positivity
  unfold H
  field_simp
  ring

private lemma H_mono {x y a : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (ha : 0 < a) :
    H y a ≤ H x a := by
  have hy := hx.trans h
  have h1 : x/(x+a) ≤ y/(y+a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold H
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ (by positivity) h1 2) 1) (by positivity)

private lemma H_gap {x : ℝ} (hx : 0 ≤ x) (h : x ≤ r) :
    (2-x^2)/75 ≤ H x 1 - H r 1 := by
  have hr : r < 3/2 := by linarith [rb.2]
  have h1 : 0 < x+1 := by positivity
  have h2 : 0 < r+1 := by linarith
  have h3 : (x+1)*(r+1) ≤ (5/2:ℝ)*(5/2) :=
    mul_le_mul (by linarith) (by linarith) h2.le (by norm_num)
  have h4 : (r-x)*4/25 ≤ r/(r+1)-x/(x+1) := by
    rw [div_sub_div _ _ h2.ne' h1.ne', le_div_iff₀ (mul_pos h2 h1)]
    linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h)]
  have h5 : 1/2 ≤ r/(r+1)+x/(x+1) := by
    have h6 : 1/2 ≤ r/(r+1) := (le_div_iff₀ h2).mpr (by linarith [rb.1])
    exact h6.trans (le_add_of_nonneg_right (by positivity))
  have h7 := mul_le_mul h4 h5 (by norm_num) (by linarith [sub_nonneg.mpr h])
  have h8 := mul_le_mul_of_nonneg_left (by linarith : r+x ≤ 3) (sub_nonneg.mpr h)
  unfold H
  linarith [r2]

private def G (x y : ℝ) := k*x^3 - y^3 - (k-5*s) - d*(x^2-1)

private lemma factor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : y^2 = 8-3*x^2) :
    G x y = (x^2-1)^2 * (k*H x 1 - 9*H y s) := by
  have h₁ := cubic x 1 hx (by norm_num)
  have h₂ := cubic y s hy sp
  have h₃ : s^3 = 5*s := by rw [pow_succ, s2]
  rw [s2, h₃, he] at h₂
  unfold G d
  linear_combination k*h₁ - h₂

private lemma endpoint : k*H r 1 - 9*H r s = δ := by
  have hf := factor rp.le rp.le (by linarith [r2])
  have h : k*(1+r) = r+5*s := div_mul_cancel₀ _ (by linarith [rp])
  have h₃ : r^3 = 2*r := by rw [pow_succ, r2]
  unfold G at hf
  rw [r2, h₃] at hf
  unfold δ
  linarith

private lemma coeff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx2 : x^2 ≤ 2) (he : y^2 = 8-3*x^2) :
    δ + (2-x^2)/15 ≤ k*H x 1 - 9*H y s := by
  have hxr : x ≤ r := (sq_le_sq₀ hx rp.le).mp (by linarith [r2])
  have hry : r ≤ y := (sq_le_sq₀ rp.le hy).mp (by linarith [r2])
  have h := H_gap hx hxr
  have hp := mul_le_mul_of_nonneg_left h (by linarith [kb.1] : 0 ≤ k)
  have hk := mul_le_mul_of_nonneg_right (by linarith [kb.1] : 5 ≤ k)
    (by linarith : 0 ≤ (2-x^2)/75)
  linarith [endpoint, H_mono rp.le hry sp]

private structure Valid (x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  bound : x^2 ≤ 2
  equation : y^2 = 8-3*x^2

private lemma small {x y : ℝ} (h : Valid x y) :
    0 ≤ G x y ∧ (G x y = 0 ↔ x^2 = 1) := by
  have hp : 0 < k*H x 1 - 9*H y s := by
    linarith [coeff h.left h.right h.bound h.equation, db.1, h.bound]
  rw [factor h.left h.right h.equation]
  exact ⟨mul_nonneg (sq_nonneg _) hp.le, by simp [hp.ne', sub_eq_zero]⟩

private lemma large {x y : ℝ} (h : Valid x y) (hl : 4/3 ≤ x^2) :
    δ ≤ G x y ∧ (G x y = δ ↔ x^2 = 2) := by
  have ht : 0 < (x^2-1)^2/15 - δ*x^2 := by
    have hb : (1/3:ℝ)^2 ≤ (x^2-1)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith [mul_le_mul_of_nonneg_left h.bound db.1.le, db.2]
  have low : δ + (2-x^2)*((x^2-1)^2/15 - δ*x^2) ≤ G x y := by
    rw [factor h.left h.right h.equation]
    linarith only [mul_le_mul_of_nonneg_left (coeff h.left h.right h.bound h.equation)
      (sq_nonneg (x^2-1))]
  rcases h.bound.eq_or_lt with hx | hx
  · have hx' : x = r := (sq_eq_sq₀ h.left rp.le).mp (hx.trans r2.symm)
    have hy' : y = r := (sq_eq_sq₀ h.right rp.le).mp (by linarith [r2, h.equation])
    rw [factor h.left h.right h.equation, hx, hx', hy', endpoint]
    norm_num
  · have hlt : δ < G x y := by linarith [mul_pos (sub_pos.mpr hx) ht]
    exact ⟨hlt.le, iff_of_false hlt.ne' hx.ne⟩

private lemma peak {a b c u v w : ℝ} (ha : Valid a u) (hb : Valid b v) (hc : Valid c w)
    (h : 4/3 ≤ a^2) :
    δ ≤ G a u + G b v + G c w ∧
    (G a u + G b v + G c w = δ ↔ a^2 = 2 ∧ b^2 = 1 ∧ c^2 = 1) := by
  obtain ⟨h₁, e₁⟩ := large ha h
  obtain ⟨h₂, e₂⟩ := small hb
  obtain ⟨h₃, e₃⟩ := small hc
  rw [← e₁, ← e₂, ← e₃]
  constructor
  · linarith
  constructor
  · intro he
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e, f, g⟩
    rw [e, f, g, add_zero, add_zero]

private def Shape (a b c : ℝ) : Prop :=
  (a^2 = 2 ∧ b^2 = 1 ∧ c^2 = 1) ∨
  (b^2 = 2 ∧ c^2 = 1 ∧ a^2 = 1) ∨
  (c^2 = 2 ∧ a^2 = 1 ∧ b^2 = 1)

private lemma normalized {a b c u v w : ℝ} (ha : Valid a u) (hb : Valid b v)
    (hc : Valid c w) (hs : a^2+b^2+c^2 = 4) :
    u^3+v^3+w^3 ≤ k*(a^3+b^3+c^3) ∧
    (u^3+v^3+w^3 = k*(a^3+b^3+c^3) ↔ Shape a b c) := by
  have idn : G a u + G b v + G c w =
      δ + k*(a^3+b^3+c^3) - (u^3+v^3+w^3) := by
    unfold G δ
    linear_combination -d * hs
  have split : 4/3 ≤ a^2 ∨ 4/3 ≤ b^2 ∨ 4/3 ≤ c^2 := by
    by_contra! h
    linarith
  constructor
  · rcases split with h | h | h
    · linarith [(peak ha hb hc h).1]
    · linarith [(peak hb hc ha h).1]
    · linarith [(peak hc ha hb h).1]
  constructor
  · intro he
    rcases split with h | h | h
    · exact Or.inl ((peak ha hb hc h).2.mp (by linarith))
    · exact Or.inr (Or.inl ((peak hb hc ha h).2.mp (by linarith)))
    · exact Or.inr (Or.inr ((peak hc ha hb h).2.mp (by linarith)))
  · rintro (e | e | e)
    · linarith [(peak ha hb hc (by linarith [e.1])).2.mpr e]
    · linarith [(peak hb hc ha (by linarith [e.1])).2.mpr e]
    · linarith [(peak hc ha hb (by linarith [e.1])).2.mpr e]

/-- Median from the vertex opposite side a, by Apollonius' formula. -/
def median (a b c : ℝ) : ℝ := √(2*b^2+2*c^2-a^2)/2

/-- The three possible hypotenuses, each with equal legs. -/
def RightIsosceles (a b c : ℝ) : Prop :=
  (a^2 = b^2+c^2 ∧ b=c) ∨ (b^2 = c^2+a^2 ∧ c=a) ∨ (c^2 = a^2+b^2 ∧ a=b)

private lemma scale {a b c t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (ha' : a^2 ≤ b^2+c^2) (hs : a^2+b^2+c^2 = 4*t^2) :
    Valid (a/t) (2*median a b c/t) := by
  have ht2 : 0 < t^2 := by positivity
  have hy : 0 ≤ 2*b^2+2*c^2-a^2 := by linarith [sq_nonneg a]
  constructor
  · positivity
  · unfold median
    positivity
  · rw [div_pow, div_le_iff₀ ht2]
    linarith
  · have h : 2*median a b c = √(2*b^2+2*c^2-a^2) := by unfold median; ring
    rw [h, div_pow, Real.sq_sqrt hy, div_pow]
    field_simp
    linarith

private lemma shape_scale {a b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hs : a^2+b^2+c^2 = 4*t^2) :
    ((a/t)^2 = 2 ∧ (b/t)^2 = 1 ∧ (c/t)^2 = 1) ↔ (a^2 = b^2+c^2 ∧ b=c) := by
  have ht2 : t^2 ≠ 0 := by positivity
  rw [div_pow, div_pow, div_pow, div_eq_iff ht2, div_eq_iff ht2, div_eq_iff ht2]
  constructor
  · rintro ⟨e,f,g⟩
    exact ⟨by linarith, (sq_eq_sq₀ hb.le hc.le).mp (by linarith)⟩
  · rintro ⟨e,rfl⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Conjecture 5, including the entire right boundary and the equality clause. -/
theorem conjecture5 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a^2 ≤ b^2+c^2) (hB : b^2 ≤ c^2+a^2) (hC : c^2 ≤ a^2+b^2) :
    median a b c ^ 3 + median b c a ^ 3 + median c a b ^ 3 ≤
      (√2 + 5*√5)/(8+8*√2) * (a^3+b^3+c^3) ∧
    (median a b c ^ 3 + median b c a ^ 3 + median c a b ^ 3 =
      (√2 + 5*√5)/(8+8*√2) * (a^3+b^3+c^3) ↔ RightIsosceles a b c) := by
  let t := √((a^2+b^2+c^2)/4)
  have ht : 0 < t := by unfold t; positivity
  have hs : a^2+b^2+c^2 = 4*t^2 := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsum : (a/t)^2+(b/t)^2+(c/t)^2 = 4 := by
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hs]
    field_simp
  have hn := normalized (scale ha ht hA hs) (scale hb ht hB (by linarith))
    (scale hc ht hC (by linarith)) hsum
  unfold Shape at hn
  rw [shape_scale hb hc ht hs, shape_scale (a := b) hc ha ht (by linarith),
      shape_scale (a := c) ha hb ht (by linarith)] at hn
  have hk : (√2 + 5*√5)/(8+8*√2) = k/8 := by
    unfold k r s
    rw [div_div]
    congr 1
    ring
  rw [hk]
  unfold RightIsosceles
  simp only [div_pow, mul_pow, ← add_div, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity : 0 < t^3),
    div_left_inj' (by positivity : t^3 ≠ 0)] at hn
  constructor
  · linarith [hn.1]
  · rw [← hn.2]
    constructor <;> intro h <;> linarith

/-- For strictly acute triangles the inequality is strict. -/
theorem acute {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a^2 < b^2+c^2) (hB : b^2 < c^2+a^2) (hC : c^2 < a^2+b^2) :
    median a b c ^ 3 + median b c a ^ 3 + median c a b ^ 3 <
      (√2 + 5*√5)/(8+8*√2) * (a^3+b^3+c^3) := by
  obtain ⟨hi, he⟩ := conjecture5 ha hb hc hA.le hB.le hC.le
  apply lt_of_le_of_ne hi
  intro h
  rcases he.mp h with e | e | e
  · exact hA.ne e.1
  · exact hB.ne e.1
  · exact hC.ne e.1

end Liu
