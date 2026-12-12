import SSIScore
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity

noncomputable section
namespace SSI
open Finset

variable {α : Type}

/-- A lower bound for a product of small perturbations of one. -/
theorem prod_lower (B : Finset α) (y : α → ℝ)
    (hy : ∀ i ∈ B, |y i| ≤ 1/6) :
    1 + (∑ i ∈ B, (y i - 6/5 * y i ^ 2)) ≤ ∏ i ∈ B, (1 + y i) := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with hB | hB
    · simp [hB]
    let T := ∑ i ∈ B, (y i - 6/5 * y i ^ 2)
    have hex : ∃ i ∈ B, 0 ≤ y i * T := by
      by_contra hn
      have hneg (i : α) (hi : i ∈ B) : y i * T < 0 :=
        lt_of_not_ge (fun h => hn ⟨i, hi, h⟩)
      have ht : T * T ≤ 0 := by
        calc
          _ = ∑ i ∈ B, (y i - 6/5 * y i ^ 2) * T := (sum_mul B _ T)
          _ ≤ 0 := by
            refine sum_nonpos fun i hi => ?_
            rw [show (y i - 6/5 * y i ^ 2) * T = (y i * T) * (1 - 6/5 * y i) by ring]
            exact mul_nonpos_of_nonpos_of_nonneg (hneg i hi).le
              (by linarith only [(abs_le.mp (hy i hi)).2])
      obtain ⟨j, hj⟩ := hB
      have hz : T = 0 := mul_self_eq_zero.mp (le_antisymm ht (mul_self_nonneg _))
      exact (hneg j hj).not_ge (by rw [hz, mul_zero])
    obtain ⟨i, hi, hs⟩ := hex
    have hl := (abs_le.mp (hy i hi)).1
    have hrec := ih (B.erase i) (erase_ssubset hi)
      (fun j hj => hy j (mem_of_mem_erase hj))
    have hsum : (∑ j ∈ B.erase i, (y j - 6/5 * y j ^ 2)) + (y i - 6/5 * y i ^ 2) = T :=
      sum_erase_add B _ hi
    rw [← prod_erase_mul B _ hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hrec (by linarith only [hl]))
    change 1 + T ≤ _
    rw [show (∑ j ∈ B.erase i, (y j - 6/5 * y j ^ 2)) = T - (y i - 6/5 * y i ^ 2)
      from eq_sub_of_add_eq hsum]
    have hp : 0 ≤ y i ^ 2 * (1 + 6*y i) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hl])
    linarith only [hs, hp]

private theorem prod_favorable (B : Finset α) (y : α → ℝ)
    (hy : ∀ i ∈ B, |y i| ≤ 1/6) (hp : 0 ≤ ∑ i ∈ B, y i)
    (hs : (∑ i ∈ B, y i ^ 2) ≤ (∑ i ∈ B, y i) / 100 + 3/4) :
    9/10 * (∑ i ∈ B, y i) ≤ ∏ i ∈ B, (1 + y i) := by
  refine le_trans ?_ (prod_lower B y hy)
  rw [sum_sub_distrib, ← mul_sum]
  linarith only [hs, hp]

/-- Both signs are used so the bound holds without choosing the sign in advance. -/
theorem prod_both (B : Finset α) (y : α → ℝ)
    (hy : ∀ i ∈ B, |y i| ≤ 1/6)
    (hs : (∑ i ∈ B, y i ^ 2) ≤ |∑ i ∈ B, y i| / 100 + 3/4) :
    9/10 * |∑ i ∈ B, y i| ≤
      (∏ i ∈ B, (1 + y i)) + ∏ i ∈ B, (1 + -y i) := by
  rcases le_total 0 (∑ i ∈ B, y i) with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    refine le_add_of_le_of_nonneg (prod_favorable B y hy h hs) (prod_nonneg fun i hi => ?_)
    linarith only [(abs_le.mp (hy i hi)).2]
  · have hy' (i : α) (hi : i ∈ B) : |-y i| ≤ 1/6 := by rw [abs_neg]; exact hy i hi
    have hp : 0 ≤ ∑ i ∈ B, -y i := by rw [sum_neg_distrib]; exact neg_nonneg.mpr h
    rw [abs_of_nonpos h, ← sum_neg_distrib] at hs ⊢
    refine le_add_of_nonneg_of_le (prod_nonneg fun i hi => ?_)
      (prod_favorable B (fun i => -y i) hy' hp (by simpa only [neg_sq] using hs))
    linarith only [(abs_le.mp (hy i hi)).1]

theorem prod_box (B : Finset α) (y : α → ℝ)
    (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1/100) (hv : 0 ≤ v ∧ v ≤ 1/100)
    (hc : u * v * B.card ≤ 3/4) (hy : ∀ i ∈ B, -v ≤ y i ∧ y i ≤ u) :
    9/10 * |∑ i ∈ B, y i| ≤
      (∏ i ∈ B, (1 + y i)) + ∏ i ∈ B, (1 + -y i) := by
  apply prod_both
  · intro i hi
    exact abs_le.mpr ⟨by linarith only [(hy i hi).1, hv.2],
      by linarith only [(hy i hi).2, hu.2]⟩
  have h := sum_le_sum (s := B) (f := fun i => y i ^ 2)
    (g := fun i => (u-v) * y i + u*v) (fun i hi => by
      linarith only [mul_nonneg (sub_nonneg.mpr (hy i hi).2) (sub_nonneg.mpr (hy i hi).1)])
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have hdiff : |u-v| ≤ 1/100 :=
    abs_le.mpr ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩
  have ha := le_abs_self ((u-v) * ∑ i ∈ B, y i)
  rw [abs_mul] at ha
  linarith only [h, hc, ha, mul_le_mul_of_nonneg_right hdiff (abs_nonneg (∑ i ∈ B, y i))]

/-- Both extremal scores are bounded using the same parameter p. -/
private theorem window (q p : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hp : q/2 ≤ p ∧ p ≤ 3*q/2) :
    q/3 ≤ p - q/64 ∧ q/3 ≤ 1-p-q/64 ∧
    q/3 ≤ (p - q/64) * (1-p-q/64) := by
  have h : 3*q/8 ≤ p*(1-p) := by
    have h₁ := sub_nonneg.mpr hp.1
    have h₂ := sub_nonneg.mpr hp.2
    have h₃ := sub_nonneg.mpr hq'
    linarith only [mul_nonneg h₁ h₂, mul_nonneg h₃ h₁, mul_nonneg hq.le h₃]
  exact ⟨by linarith only [hp.1, hq], by linarith only [hp.2, hq', hq],
    by linarith only [h, sq_nonneg q, hq]⟩

theorem window_open (q p : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hp : q/2 ≤ p ∧ p ≤ 3*q/2) (x : α → ℝ) (hx : ∀ i, |x i - p| ≤ q/64)
    (i : α) : 0 < x i ∧ x i < 1 := by
  obtain ⟨h₁, h₂, _⟩ := window q p hq hq' hp
  obtain ⟨hl, hr⟩ := abs_le.mp (hx i)
  exact ⟨by linarith only [h₁, hl, hq], by linarith only [h₂, hr, hq]⟩

variable [DecidableEq α]

private theorem score_prod (q t p : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1/256) (hp : q/2 ≤ p ∧ p ≤ 3*q/2)
    (x : α → ℝ) (hx : ∀ i, |x i - p| ≤ q/64)
    (B : Finset α) (hB : q*t^2 * B.card ≤ 4) (S : Finset α) :
    9/10 * (q*t/4) * |∑ i ∈ B, Z x i S| ≤
      (∏ i ∈ B, (1 + q*t/4 * Z x i S)) + ∏ i ∈ B, (1 + -(q*t/4 * Z x i S)) := by
  obtain ⟨h₁, h₂, h₃⟩ := window q p hq hq' hp
  have hp₁ : 0 < p-q/64 := by linarith only [h₁, hq]
  have hp₂ : 0 < 1-p-q/64 := by linarith only [h₂, hq]
  have hl : 0 < q*t/4 := by positivity
  have hd (z : ℝ) (hz : q/3 ≤ z) : 0 ≤ q*t/4/z ∧ q*t/4/z ≤ 1/100 := by
    have hz' : 0 < z := by linarith only [hz, hq]
    exact ⟨div_nonneg hl.le hz'.le, (div_le_iff₀ hz').mpr
      (by linarith only [hz, hq, mul_le_mul_of_nonneg_left ht' hq.le])⟩
  have hc : q*t/4/(p-q/64) * (q*t/4/(1-p-q/64)) * B.card ≤ 3/4 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hp₁ hp₂)]
    linarith only [h₃, mul_le_mul_of_nonneg_left hB hq.le]
  have hs (i : α) (_ : i ∈ B) :
      -(q*t/4/(1-p-q/64)) ≤ q*t/4 * Z x i S ∧ q*t/4 * Z x i S ≤ q*t/4/(p-q/64) := by
    have hi := window_open q p hq hq' hp x hx i
    obtain ⟨hlow, hhigh⟩ := abs_le.mp (hx i)
    unfold Z
    split
    · rw [← mul_div_assoc, mul_one]
      exact ⟨(neg_nonpos.mpr (hd _ h₂).1).trans (div_nonneg hl.le hi.1.le),
        div_le_div_of_nonneg_left hl.le hp₁ (by linarith only [hlow])⟩
    · rw [mul_neg, ← mul_div_assoc, mul_one]
      exact ⟨neg_le_neg (div_le_div_of_nonneg_left hl.le hp₂ (by linarith only [hhigh])),
        (neg_nonpos.mpr (div_nonneg hl.le (sub_nonneg.mpr hi.2.le))).trans (hd _ h₁).1⟩
  have h := prod_box B (fun i => q*t/4 * Z x i S) _ _ (hd _ h₁) (hd _ h₂) hc hs
  rw [← mul_sum, abs_mul, abs_of_pos hl, ← mul_assoc] at h
  exact h

variable [Fintype α]

theorem mass_bump (x : α → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (B : Finset α) (d : ℝ) (S : Finset α) :
    mass univ (bump x B d) S = mass univ x S * ∏ i ∈ B, (1 + d * Z x i S) := by
  unfold mass
  rw [← Fintype.prod_ite_mem B (fun i => 1 + d * Z x i S), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · simp only [bump, ite_eq_left hi, Z]
    have h0 := (hx i).1.ne'
    have h1 := (sub_pos.mpr (hx i).2).ne'
    split
    · rw [mul_add, mul_one, mul_left_comm (x i) d, mul_div_cancel₀ _ h0, mul_one]
    · rw [mul_add, mul_one, mul_left_comm (1 - x i) d, mul_neg, mul_div_cancel₀ _ h1]
      ring
  · simp [bump, hi]

private theorem shifted_term (q t p : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1/256) (hp : q/2 ≤ p ∧ p ≤ 3*q/2)
    (x : α → ℝ) (hx : ∀ i, |x i - p| ≤ q/64)
    (B : Finset α) (hB : q*t^2 * B.card ≤ 4)
    (f g : Game α) (hg : ∀ S, |f S| ≤ q*t^2 * g S) (S : Finset α) :
    |mass univ x S * ((∑ i ∈ B, Z x i S) * f S)| ≤
    (9*t/2) * (mass univ (bump x B (q*t/4)) S * g S +
      mass univ (bump x B (-(q*t/4))) S * g S) := by
  have hx' := window_open q p hq hq' hp x hx
  have hm := mass_nonneg x (fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩) univ S
  have hg' : 0 ≤ g S := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans (hg S)) (by positivity)
  have hscore := score_prod q t p hq hq' ht ht' hp x hx B hB S
  have hscore' := mul_le_mul_of_nonneg_left hscore
    (show 0 ≤ (9*t/2) * (mass univ x S * g S) by positivity)
  rw [abs_mul, abs_of_nonneg hm, abs_mul, mass_bump x hx', mass_bump x hx']
  simp only [neg_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hg S) (abs_nonneg _)) hm).trans ?_
  have hn : 0 ≤ q*t^2 * mass univ x S * g S * |∑ i ∈ B, Z x i S| := by positivity
  linarith only [hscore', hn]

theorem shifted (q t p : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1/256) (hp : q/2 ≤ p ∧ p ≤ 3*q/2)
    (x : α → ℝ) (hx : ∀ i, |x i - p| ≤ q/64)
    (B : Finset α) (hB : q*t^2 * B.card ≤ 4)
    (f g : Game α) (hg : ∀ S, |f S| ≤ q*t^2 * g S) :
    |avg x (D B f)| ≤ (9*t/2) *
      (avg (bump x B (q*t/4)) g + avg (bump x B (-(q*t/4))) g) := by
  rw [score x (window_open q p hq hq' hp x hx)]
  unfold avg
  rw [← sum_add_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun S _ => shifted_term q t p hq hq' ht ht' hp x hx B hB f g hg S)

end SSI

#print axioms SSI.prod_lower
#print axioms SSI.prod_both
#print axioms SSI.prod_box
#print axioms SSI.window_open
#print axioms SSI.mass_bump
#print axioms SSI.shifted
