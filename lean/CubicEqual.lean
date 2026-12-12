import CubicResidue

namespace BinomialRows.Cubic

theorem jump_equal {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (hu : a.u = b.u) (hh : a.h = b.h) (hv : b.v < a.v) : Jump B a b := by
  have hu0 : (0 : ℤ) < (a.u : ℤ) := by exact_mod_cast ha.1
  have huh : (a.u : ℤ) < (a.h : ℤ) := by exact_mod_cast ha.2.1
  have hhB : (a.h : ℤ) ≤ (B : ℤ) := by exact_mod_cast ha.2.2.1
  have hav : 2 * (a.v : ℤ) < (a.h : ℤ) := by exact_mod_cast ha.2.2.2.2
  have hbv : 2 * (b.v : ℤ) < (a.h : ℤ) := by
    rw [hh]
    exact_mod_cast hb.2.2.2.2
  have hv' : (b.v : ℤ) < (a.v : ℤ) := by exact_mod_cast hv
  have hh1 : (1 : ℤ) < (a.h : ℤ) := by omega
  have hh0 : (0 : ℤ) < (a.h : ℤ) := by omega
  obtain ⟨e, he, he', hemod⟩ :=
    hit_residue ha ((a.h : ℤ) + 1) 0 1 (by omega) hh1
  simp only [add_zero] at hemod
  obtain ⟨j, hj, hj', hjmod⟩ :=
    hit_residue ha (1 - (a.h : ℤ)) (2 * (a.v : ℤ)) 0 (by omega) hh0
  let q : ℤ := ((a.u : ℤ) * e) / (a.h : ℤ)
  let t : ℤ := ((a.u : ℤ) * j + 2 * (a.v : ℤ)) / (a.h : ℤ)
  have hE : (a.u : ℤ) * e = 1 + (a.h : ℤ) * q := by
    have h := Int.emod_add_mul_ediv ((a.u : ℤ) * e) (a.h : ℤ)
    rw [hemod] at h
    exact h.symm
  have hJ : (a.u : ℤ) * j + 2 * (a.v : ℤ) = (a.h : ℤ) * t := by
    have h := Int.emod_add_mul_ediv ((a.u : ℤ) * j + 2 * (a.v : ℤ)) (a.h : ℤ)
    rw [hjmod, zero_add] at h
    exact h.symm
  have hnum : (b.u : ℤ) * (j + e) + 2 * (b.v : ℤ) =
      ((a.h : ℤ) + 1 - 2 * (a.v : ℤ) + 2 * (b.v : ℤ)) +
        (a.h : ℤ) * (t + q - 1) := by
    rw [← hu]
    linear_combination hE + hJ
  have hrem0 : 0 ≤ (a.h : ℤ) + 1 - 2 * (a.v : ℤ) + 2 * (b.v : ℤ) := by omega
  have hremh : (a.h : ℤ) + 1 - 2 * (a.v : ℤ) + 2 * (b.v : ℤ) < (a.h : ℤ) := by
    omega
  have hcrossDiv : ((b.u : ℤ) * (j + e) + 2 * (b.v : ℤ)) / (b.h : ℤ) =
      t + q - 1 := by
    rw [← hh, hnum, Int.add_mul_ediv_left _ _ hh0.ne',
      Int.ediv_eq_zero_of_lt hrem0 hremh, zero_add]
  have hcross : level b (j + e) - level a j = 3 * e + q - 1 := by
    unfold level
    rw [hcrossDiv]
    change 3 * (j + e) + (t + q - 1) - (3 * j + t) = 3 * e + q - 1
    ring
  have hmaxDiv : ((a.u : ℤ) * e + (a.h : ℤ) - 1) / (a.h : ℤ) = q + 1 := by
    have hnum' : (a.u : ℤ) * e + (a.h : ℤ) - 1 = (a.h : ℤ) * (q + 1) := by
      linear_combination hE
    rw [hnum', Int.mul_ediv_cancel_left _ hh0.ne']
  obtain ⟨i, hi, hi', hinc⟩ := max_step ha (-(8 * (B : ℤ))) e
  rw [hmaxDiv] at hinc
  have hi0 : i ≤ 0 := by omega
  have hie0 : i + e ≤ 0 := by omega
  have hj0 : j ≤ 0 := by omega
  have hje0 : ¬j + e ≤ 0 := by omega
  refine ⟨i, j, e, hi, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · simp only [blend, hi0, hie0, hj0, hje0, ↓reduceIte]
    omega

end BinomialRows.Cubic
