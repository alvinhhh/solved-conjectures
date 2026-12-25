import JacobiSigns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace JacobiRegion

/-- Generalized real binomial coefficient given by the product of `k` falling linear factors
`x, x-1, ..., x-(k-1)` divided by `k!`. -/
def binom (x : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (k.factorial : ℝ)

/-- The Jacobi polynomial `P_n^{(a,b)}(t)`, by the binomial formula DLMF 18.5.8. -/
def jacobi (n : ℕ) (a b t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    binom ((n : ℝ) + a) (n - k) * binom ((n : ℝ) + b) k *
      ((t + 1) / 2) ^ (n - k) * ((t - 1) / 2) ^ k

private lemma rising_eq_prod_range (a : ℝ) (n : ℕ) :
    rising a n = ∏ i ∈ Finset.range n, (a + 1 + (i : ℝ)) := by
  unfold rising
  exact (Finset.prod_range (fun i : ℕ => a + 1 + (i : ℝ))).symm

private lemma rising_succ (a : ℝ) (n : ℕ) :
    rising a (n + 1) = rising a n * (a + 1 + (n : ℝ)) := by
  rw [rising_eq_prod_range a (n + 1), rising_eq_prod_range a n, Finset.prod_range_succ]

/-- The `j` falling factors starting at `m + j + a` extend `rising a m` to `rising a (m + j)`. -/
private lemma falling_mul_rising (a : ℝ) (m j : ℕ) :
    (∏ i ∈ Finset.range j, ((m : ℝ) + (j : ℝ) + a - (i : ℝ))) * rising a m =
      rising a (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprod : ∏ i ∈ Finset.range (j + 1), ((m : ℝ) + ((j + 1 : ℕ) : ℝ) + a - (i : ℝ)) =
        (∏ i ∈ Finset.range j, ((m : ℝ) + (j : ℝ) + a - (i : ℝ))) *
          (a + 1 + ((m + j : ℕ) : ℝ)) := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        ring
      · push_cast
        ring
    rw [hprod, ← Nat.add_assoc, rising_succ, ← ih]
    ring

/-- The field identity behind one summand, with the three cancellations made explicit. -/
private lemma jacobi_alg {P Q ra rb An Bn c kf jf nf x y : ℝ}
    (hA : P * ra = An) (hB : Q * rb = Bn) (hc : c * kf * jf = nf)
    (hra : ra ≠ 0) (hrb : rb ≠ 0) (hc0 : c ≠ 0) :
    P / jf * (Q / kf) * x * y = An * Bn / nf * (c * (y / ra * (x / rb))) := by
  subst hA hB hc
  have ea : ra * ra⁻¹ = 1 := mul_inv_cancel₀ hra
  have eb : rb * rb⁻¹ = 1 := mul_inv_cancel₀ hrb
  have ec : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination
    (-(P * Q * x * y * jf⁻¹ * kf⁻¹)) * ea +
    (-(P * Q * x * y * jf⁻¹ * kf⁻¹) * (ra * ra⁻¹)) * eb +
    (-(P * Q * x * y * jf⁻¹ * kf⁻¹) * (ra * ra⁻¹) * (rb * rb⁻¹)) * ec

private lemma jacobi_term {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (t : ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    binom ((n : ℝ) + a) (n - k) * binom ((n : ℝ) + b) k *
        ((t + 1) / 2) ^ (n - k) * ((t - 1) / 2) ^ k =
      (rising a n * rising b n / (n.factorial : ℝ)) *
        ((n.choose k : ℝ) *
          ((((t - 1) / 2) ^ k / rising a k) * (((t + 1) / 2) ^ (n - k) / rising b (n - k)))) := by
  have hkn : k + (n - k) = n := by omega
  have hnk : n - k + k = n := by omega
  have hcast : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by rw [← Nat.cast_add, hkn]
  have hcast' : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by rw [← Nat.cast_add, hnk]
  have hA : (∏ i ∈ Finset.range (n - k), ((n : ℝ) + a - (i : ℝ))) * rising a k =
      rising a n := by
    have h := falling_mul_rising a k (n - k)
    rw [hcast, hkn] at h
    exact h
  have hB : (∏ i ∈ Finset.range k, ((n : ℝ) + b - (i : ℝ))) * rising b (n - k) =
      rising b n := by
    have h := falling_mul_rising b (n - k) k
    rw [hcast', hnk] at h
    exact h
  have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hc0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  unfold binom
  exact jacobi_alg hA hB hc (rising_pos ha k).ne' (rising_pos hb (n - k)).ne' hc0

/-- The binomial formula rewritten as a `rising`-normalized binomial sum. -/
theorem jacobi_sum (n : ℕ) {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (t : ℝ) :
    jacobi n a b t = (rising a n * rising b n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        ((((t - 1) / 2) ^ k / rising a k) * (((t + 1) / 2) ^ (n - k) / rising b (n - k))) := by
  unfold jacobi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact jacobi_term ha hb t (Nat.le_of_lt_succ (Finset.mem_range.mp hk))


open MeasureTheory Set

/-- The two-sided region gives a Jacobi volume for every admissible real pair. -/
theorem jacobi_volume (n : ℕ) {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 1 ≤ t) :
    jacobi n a b t =
      (rising a n * rising b n / (n.factorial : ℝ)) *
        volume.real (region n a b ((t+1)/2) ((t-1)/2)) := by
  rw [volume_region n ha hb (by linarith : 0 ≤ (t+1)/2) (by linarith : 0 ≤ (t-1)/2)]
  exact jacobi_sum n ha hb t

private lemma sector_zero {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i)
    {u : ℝ} (hu : 0 ≤ u) :
    y ∈ sector (Fin n) 0 u ↔ ∑ i, y i ≤ u := by
  constructor
  · intro h
    cases isEmpty_or_nonempty (Fin n) with
    | inl h0 => simpa using hu
    | inr h1 =>
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
      simpa using h.2 i (fun j => hi j (Finset.mem_univ _))
  · intro h
    exact ⟨hy, fun _ _ => by simpa using h⟩

/-- With zero parameters this is exactly Nevskii's original region. -/
theorem legendre_region (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    region n 0 0 ((t+1)/2) ((t-1)/2) =
    {x : Fin n → ℝ | (∑ i, |x i|) + |1 - ∑ i, x i| ≤ t} := by
  ext x
  have habs : (∑ i, |x i|) = (∑ i, max (x i) 0) + ∑ i, max (-x i) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (x i) with hi|hi
    · rw [abs_of_nonneg hi, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), add_zero]
    · rw [abs_of_nonpos hi, max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_add]
  have hsum : (∑ i, x i) = (∑ i, max (x i) 0) - ∑ i, max (-x i) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (x i) with hi|hi
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
  simp only [region, mem_ofPred_eq]
  rw [sector_zero _ (fun _ => le_max_right _ _) (by linarith : 0 ≤ (t-1)/2),
      sector_zero _ (fun _ => le_max_right _ _) (by linarith : 0 ≤ (t+1)/2), habs, hsum,
      ← le_sub_iff_add_le', abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

private lemma rising_zero (n : ℕ) : rising 0 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Nevskii's Legendre identity in the binomial normalization. -/
theorem legendre_volume (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    jacobi n 0 0 t = (n.factorial : ℝ) *
      volume.real {x : Fin n → ℝ | (∑ i, |x i|) + |1 - ∑ i, x i| ≤ t} := by
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [jacobi_volume n (by norm_num : (-1:ℝ) < 0) (by norm_num) ht,
    legendre_region n ht, rising_zero, mul_div_cancel_right₀ _ hf]

end JacobiRegion

#print axioms JacobiRegion.binom
#print axioms JacobiRegion.jacobi
#print axioms JacobiRegion.jacobi_sum
#print axioms JacobiRegion.jacobi_volume
#print axioms JacobiRegion.legendre_region
#print axioms JacobiRegion.legendre_volume
