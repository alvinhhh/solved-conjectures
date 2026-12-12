import CubicResidue
import Mathlib.Tactic.Linarith

namespace BinomialRows.Cubic

private def gap (a b : Param) (e : ℤ) : ℤ :=
  ((a.u : ℤ) * e + a.h - 1) / a.h - ((b.u : ℤ) * e) / b.h

private lemma crosses_two (f : ℤ → ℤ) (hz : f 0 = 0)
    (hs : ∀ e, f (e + 1) ≤ f e + 1) (n : ℕ) (hend : 2 ≤ f n) :
    ∃ e : ℤ, 0 < e ∧ e ≤ n ∧ f e = 2 := by
  induction n with
  | zero => simp [hz] at hend
  | succ n ih =>
    rw [Nat.cast_succ] at hend ⊢
    by_cases h : 2 ≤ f n
    · obtain ⟨e, he, he', heq⟩ := ih h
      exact ⟨e, he, by omega, heq⟩
    · have := hs n
      exact ⟨(n : ℤ) + 1, by omega, le_rfl, by omega⟩

private lemma gap_step {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b) (e : ℤ) :
    gap a b (e + 1) ≤ gap a b e + 1 := by
  have hu : (a.u : ℤ) < a.h := by exact_mod_cast ha.2.1
  have hA : (0 : ℤ) < a.h := by omega
  have hB : (0 : ℤ) < b.h := by exact_mod_cast hb.1.trans hb.2.1
  have hceil : ((a.u : ℤ) * (e + 1) + a.h - 1) / a.h ≤
      ((a.u : ℤ) * e + a.h - 1) / a.h + 1 := by
    have h := Int.add_mul_ediv_left ((a.u : ℤ) * e + a.h - 1) 1 hA.ne'
    rw [← h]
    apply Int.ediv_le_ediv hA
    linarith only [hu]
  have hfloor : (b.u : ℤ) * e / b.h ≤ (b.u : ℤ) * (e + 1) / b.h := by
    apply Int.ediv_le_ediv hB
    rw [mul_add, mul_one]
    omega
  unfold gap
  omega

private lemma gap_end {a b : Param} (hA : (0 : ℤ) < a.h) (hB : (0 : ℤ) < b.h)
    (hs : b.u * a.h < a.u * b.h) {D : ℤ} (hD : (a.h : ℤ) < D)
    (hr : ((b.u : ℤ) * D) % b.h = (b.h : ℤ) - 1) : 2 ≤ gap a b D := by
  have hc : (b.u : ℤ) * a.h < (a.u : ℤ) * b.h := by exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_left
    (show (b.u : ℤ) * a.h + 1 ≤ (a.u : ℤ) * b.h by omega) (show 0 ≤ D by omega)
  have hq := Int.emod_add_mul_ediv ((b.u : ℤ) * D) b.h
  rw [hr] at hq
  have hq' := congrArg (fun x : ℤ => (a.h : ℤ) * x) hq
  have hlt : ((b.u : ℤ) * D / b.h + 1) * a.h < (a.u : ℤ) * D := by
    apply (Int.mul_lt_mul_left hB).mp
    linarith only [hm, hq', hD]
  have hc' : (b.u : ℤ) * D / b.h + 2 ≤ ((a.u : ℤ) * D + a.h - 1) / a.h := by
    apply (Int.le_ediv_iff_mul_le hA).mpr
    rw [add_mul] at hlt ⊢
    rw [one_mul] at hlt
    omega
  unfold gap
  omega

theorem jump_different {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (hs : b.u * a.h < a.u * b.h) : Jump B a b := by
  have hA : (0 : ℤ) < a.h := by exact_mod_cast ha.1.trans ha.2.1
  have hB : (0 : ℤ) < b.h := by exact_mod_cast hb.1.trans hb.2.1
  have haB := ha.2.2.1
  have hbB := hb.2.2.1
  obtain ⟨D, hD, hD', hr⟩ :=
    hit_residue hb ((a.h : ℤ) + 1) 0 ((b.h : ℤ) - 1) (by omega) (by omega)
  rw [add_zero] at hr
  have hend : 2 ≤ gap a b (D.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]
    exact gap_end hA hB hs (by omega) hr
  have hz : gap a b 0 = 0 := by
    have hh : ((a.h : ℤ) - 1) / a.h = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [gap, hh]
  obtain ⟨e, he, he', hgap⟩ := crosses_two (gap a b) hz (gap_step ha hb) D.toNat hend
  obtain ⟨i, hi, hi', hmax⟩ := max_step ha (-(8 * (B : ℤ))) e
  obtain ⟨j, hj, hj', hmin⟩ := min_step hb 1 e
  refine ⟨i, j, e, hi, he, by omega, by omega, ?_⟩
  unfold blend
  rw [ite_eq_left (show i + e ≤ 0 by omega), ite_eq_right (show ¬ j ≤ 0 by omega),
    ite_eq_left (show i ≤ 0 by omega), ite_eq_right (show ¬ j + e ≤ 0 by omega)]
  unfold gap at hgap
  omega

end BinomialRows.Cubic
