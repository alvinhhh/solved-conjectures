import FisherAmp
import FisherMoment

set_option autoImplicit false
set_option warningAsError true

namespace RadialDesign

variable {L : Type*} [Fintype L]

/-- Recover a paired row bound from the scalar sign test. -/
theorem paired (r s : ℝ) (p : ℕ) (hr : 0 < r) (hs : 0 < s)
    (g f h : L → ℝ) (hg : ∀ l, 0 < g l) (hf : ∀ l, 0 < f l)
    (hcert : 0 ≤ 7 / 8 * (amp ((tau r)^p) ((tau s)^p) - 1) +
      ∑ l, (amp (g l) (f l) - 1) * h l) :
    2 * r^p * s^p * (1 + ∑ l, h l) + 1 / 8 * (r^p - s^p)^2 ≤
      (r^p)^2 * (1 + ∑ l, s^p * f l / (r^p * g l) * h l) +
      (s^p)^2 * (1 + ∑ l, r^p * g l / (s^p * f l) * h l) := by
  have hR := pow_pos hr p
  have hS := pow_pos hs p
  have hc : 0 ≤ 7 / 8 * (amp (r^p) (s^p) - 1) +
      ∑ l, (amp (g l) (f l) - 1) * h l := by
    linarith only [hcert, contract r s p hr hs]
  have base : 2 * r^p * s^p * (7 / 8 * (amp (r^p) (s^p) - 1)) =
      (r^p)^2 + (s^p)^2 - 2 * r^p * s^p - 1 / 8 * (r^p - s^p)^2 := by
    unfold amp
    field_simp
    ring
  have term : 2 * r^p * s^p * (∑ l, (amp (g l) (f l) - 1) * h l) =
      (r^p)^2 * (∑ l, s^p * f l / (r^p * g l) * h l) +
      (s^p)^2 * (∑ l, r^p * g l / (s^p * f l) * h l) -
      2 * r^p * s^p * (∑ l, h l) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hg' := hg l
    have hf' := hf l
    unfold amp
    field_simp
    ring
  have hx := mul_nonneg (show 0 ≤ 2 * r^p * s^p by positivity) hc
  rw [mul_add, base, term] at hx
  linarith only [hx]

/-- A certified kernel and the harmonic moments imply the cardinality bound
    and rigidity of every equality case. -/
theorem certified_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (r : I → ℝ) (p D : ℕ) (G : L → I → ℝ) (h : L → ℝ → ℝ)
    (u : I → I → ℝ) (K : ℝ → ℝ)
    (hr : ∀ i, 0 < r i) (hg : ∀ l i, 0 < G l i)
    (hu : ∀ i, u i i = 1) (hsymm : ∀ i j, u i j = u j i)
    (hK : ∀ t, K t = 1 + ∑ l, h l t) (hD : K 1 = (D : ℝ))
    (hmoment : ∀ i l, ∑ j, r j ^ p * G l j * h l (u i j) = 0)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ K (u i j))
    (hcert : ∀ i j, i ≠ j →
      0 ≤ 7 / 8 * (amp ((tau (r i))^p) ((tau (r j))^p) - 1) +
        ∑ l, (amp (G l i) (G l j) - 1) * h l (u i j)) :
    ((∑ i, ∑ j ∈ Finset.univ.erase i,
        (2 * r i ^ p * r j ^ p * K (u i j) + 1 / 8 * (r i ^ p - r j ^ p)^2)) ≤
      2 * ((Fintype.card I : ℝ) - (D : ℝ)) * ∑ i, (r i ^ p)^2) ∧
    (D : ℝ) ≤ (Fintype.card I : ℝ) ∧
    ((Fintype.card I : ℝ) = (D : ℝ) →
      (∀ i j, r i ^ p = r j ^ p) ∧ (∀ i j, i ≠ j → K (u i j) = 0)) := by
  refine harmonic_radial_theorem (fun i => r i ^ p) (fun l i => r i ^ p * G l i)
    h u K D (1 / 8) (fun i => pow_pos (hr i) p) (by norm_num)
    (fun l i => (mul_pos (pow_pos (hr i) p) (hg l i)).ne')
    hu hK hD hmoment hnonneg ?_
  intro i j hij
  rw [hK, hsymm j i]
  exact paired (r i) (r j) p (hr i) (hr j) (fun l => G l i) (fun l => G l j)
    (fun l => h l (u i j)) (fun l => hg l i) (fun l => hg l j) (hcert i j hij)

end RadialDesign

#print axioms RadialDesign.paired
#print axioms RadialDesign.certified_bound
