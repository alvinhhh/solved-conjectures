import LiggettSix
import Mathlib.Tactic.LinearCombination

/-!
# No fixed constant works in the alternative inequality

For the parenthetical condition in Liggett's Conjecture 6, the only
in-range comparison in degree four tests the product of coefficients
one and three against the product of the constant and leading terms.
-/

open Polynomial
noncomputable section
namespace LiggettSix

def quartic (b : ℝ) : ℝ[X] :=
  C 1 + C b * X + C (1 / 4) * X ^ 2 + C b * X ^ 3 + X ^ 4

lemma quartic_degree (b : ℝ) : (quartic b).natDegree = 4 := by
  unfold quartic
  compute_degree!

private lemma product_nonnegative (l : List ℝ[X]) (h : ∀ p ∈ l, Nonnegative p) :
    Nonnegative l.prod := by
  induction l with
  | nil =>
    intro i
    simp only [List.prod_nil, coeff_one]
    split <;> norm_num
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    intro i
    rw [List.prod_cons, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ha x.1) (hl x.2)

private lemma positive_factor (l : List ℝ[X]) (h : 0 < l.prod.natDegree) :
    ∃ p ∈ l, 0 < p.natDegree := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.prod_cons] at h
    by_cases ha : 0 < a.natDegree
    · exact ⟨a, List.mem_cons_self, ha⟩
    have hadd := h.trans_le natDegree_mul_le
    obtain ⟨p,hp,hd⟩ := ih (by omega)
    exact ⟨p, List.mem_cons_of_mem _ hp, hd⟩

/-- Extract any nonconstant factor. The rest of the product still has
nonnegative coefficients, regardless of how many constants were present. -/
private lemma quartic_split (f : ℝ[X]) (hd : f.natDegree = 4) (h : P3 f) :
    ∃ p q : ℝ[X], p * q = f ∧ Nonnegative p ∧ Nonnegative q ∧
      ((p.natDegree = 1 ∧ q.natDegree = 3) ∨ (p.natDegree = 2 ∧ q.natDegree = 2)) := by
  classical
  obtain ⟨l, hl, hp⟩ := h
  obtain ⟨p, hm, hpos⟩ := positive_factor l (by rw [hl, hd]; decide)
  let q := (l.erase p).prod
  have eq : p * q = f := (List.prod_erase hm).trans hl
  have nh : f ≠ 0 := by
    rintro rfl
    simp at hd
  have pp : p ≠ 0 := fun hz => nh (eq.symm.trans (by rw [hz, zero_mul]))
  have qq : q ≠ 0 := fun hz => nh (eq.symm.trans (by rw [hz, mul_zero]))
  have hs : p.natDegree + q.natDegree = 4 := by
    rw [← natDegree_mul pp qq, eq, hd]
  have hq : Nonnegative q := product_nonnegative _ fun x hx =>
    (hp x (List.mem_of_mem_erase hx)).2
  obtain ⟨hle, hp'⟩ := hp p hm
  by_cases h3 : p.natDegree = 3
  · exact ⟨q,p,(mul_comm q p).trans eq,hq,hp',Or.inl ⟨by omega,h3⟩⟩
  exact ⟨p,q,eq,hp',hq,by omega⟩

private lemma coeff_two (p q : ℝ[X]) : (p * q).coeff 2 =
    p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]

private lemma coeff_three (p q : ℝ[X]) (hp : p.natDegree = 1) : (p * q).coeff 3 =
    p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 := by
  have h2 : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h3 : p.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,h2,h3]

private lemma linear_cubic {b s u v w t z : ℝ} (hb : 2 ≤ b)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (h1 : u + s = b) (h2 : v + z = 1/4) (h3 : w + t = b)
    (hsw : s * w = 1) (huz : u = w * z) (htv : t = s * v) : False := by
  have su : u ≤ b * (1/4) := by
    rw [huz]
    exact mul_le_mul (by linarith only [ht,h3]) (by linarith only [hv,h2]) hz (by linarith)
  have st : t ≤ b * (1/4) := by
    rw [htv]
    exact mul_le_mul (by linarith only [hu,h1]) (by linarith only [hz,h2]) hv (by linarith)
  have hsl : 3/2 ≤ s := by linarith only [h1,hb,su]
  have hwl : 3/2 ≤ w := by linarith only [h3,hb,st]
  have h := mul_le_mul hsl hwl (by norm_num) hs
  linarith only [h,hsw]

theorem quartic_not_P3 (b : ℝ) (hb : 2 ≤ b) : ¬ P3 (quartic b) := by
  intro h
  obtain ⟨p,q,he,hp,hq,split⟩ := quartic_split _ (quartic_degree b) h
  have h0 : p.coeff 0 * q.coeff 0 = 1 := by
    rw [← mul_coeff_zero, he]
    norm_num [quartic,coeff_X,coeff_one]
  have h1 : p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 = b := by
    rw [← mul_coeff_one, he]
    norm_num [quartic,coeff_X,coeff_one]
  have h2 := coeff_two p q
  rw [he] at h2
  norm_num [quartic,coeff_X,coeff_one] at h2
  have h4 : (p * q).coeff 4 = 1 := by rw [he]; norm_num [quartic,coeff_X,coeff_one]
  rcases split with ⟨dp,dq⟩ | ⟨dp,dq⟩
  · have h3 := coeff_three p q dp
    rw [he] at h3
    norm_num [quartic,coeff_X,coeff_one] at h3
    have htop : p.coeff 1 * q.coeff 3 = 1 :=
      (coeff_mul_add_eq_of_natDegree_le dp.le dq.le).symm.trans h4
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < 2 by omega),
      zero_mul, add_zero] at h2
    refine linear_cubic hb (mul_nonneg (hp 1) (hq 0)) (mul_nonneg (hp 0) (hq 1))
      (mul_nonneg (hp 0) (hq 2))
      (mul_nonneg (hp 1) (hq 2)) (mul_nonneg (hp 1) (hq 1)) h1 h2.symm h3.symm ?_ ?_ ?_
    · calc
        _ = p.coeff 0 * q.coeff 0 * (p.coeff 1 * q.coeff 3) := by ring
        _ = 1 := by rw [h0, htop, one_mul]
    · linear_combination -(p.coeff 0 * q.coeff 1) * htop
    · linear_combination -(p.coeff 1 * q.coeff 2) * h0
  · have htop : p.coeff 2 * q.coeff 2 = 1 :=
      (coeff_mul_add_eq_of_natDegree_le dp.le dq.le).symm.trans h4
    have hA := mul_nonneg (hp 0) (hq 2)
    have hB := mul_nonneg (hp 1) (hq 1)
    have hC := mul_nonneg (hp 2) (hq 0)
    have hm : (p.coeff 0 * q.coeff 2) * (p.coeff 2 * q.coeff 0) = 1 := by
      calc
        _ = p.coeff 0 * q.coeff 0 * (p.coeff 2 * q.coeff 2) := by ring
        _ = 1 := by rw [h0,htop,one_mul]
    have hA' : p.coeff 0 * q.coeff 2 ≤ 1/4 := by linarith only [h2,hB,hC]
    have hC' : p.coeff 2 * q.coeff 0 ≤ 1/4 := by linarith only [h2,hB,hA]
    linarith only [hm, mul_le_mul hA' hC' hC (by norm_num)]

/-- Even a constant chosen before the polynomial cannot force P₃. -/
theorem no_uniform_constant (a : ℝ) :
    ∃ f : ℝ[X], f.natDegree = 4 ∧ (∀ i, i ≤ f.natDegree → 0 < f.coeff i) ∧
      (∀ i, 2 ≤ i → i + 2 ≤ f.natDegree →
        a * f.coeff (i - 2) * f.coeff (i + 2) < f.coeff (i - 1) * f.coeff (i + 1)) ∧
      ¬ P3 f := by
  let b := max a 2
  have hb : 2 ≤ b := le_max_right _ _
  have hba : a ≤ b := le_max_left _ _
  refine ⟨quartic b, quartic_degree b, ?_, ?_, quartic_not_P3 b hb⟩
  · rw [quartic_degree]
    intro i hi
    interval_cases i <;> norm_num [quartic,coeff_X,coeff_one] <;> linarith
  · rw [quartic_degree]
    intro i hi h
    have : i = 2 := by omega
    subst i
    norm_num [quartic,coeff_X,coeff_one]
    nlinarith

#print axioms quartic_not_P3
#print axioms no_uniform_constant
end LiggettSix
