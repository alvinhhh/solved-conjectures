import CubicRanks
import RowsBinary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace BinomialRows.Cubic

open Finset

private def total (w : Bits) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (occ [1] w), f i (rank w i)

private theorem total_snoc (w : Bits) (b : Fin 2) (f : ℕ → ℕ → ℕ) :
    total (w ++ [b]) f = total w f + if 1 = b then f (occ [1] w) (occ [0] w) else 0 := by
  have prior : (∑ i ∈ range (occ [1] w), f i (rank (w ++ [b]) i)) = total w f := by
    apply sum_congr rfl
    intro i hi
    rw [rank_append, ite_eq_left (mem_range.mp hi)]
  unfold total at *
  rw [counts_append]
  by_cases hb : 1 = b
  · subst b
    rw [show occ [1] ([1] : Bits) = 1 by decide, sum_range_succ, prior, rank_append]
    simp [rank]
  · rw [show occ [1] [b] = 0 by simp [occ, hb], Nat.add_zero, prior, ite_eq_right hb, Nat.add_zero]

private theorem rank_identities (w : Bits) :
    total w (fun _ x => x) = occ [0,1] w ∧
    total w (fun i x => i * x) + occ [0,1,1] w + occ [0,1] w = occ [1] w * occ [0,1] w ∧
    total w (fun _ x => x ^ 2) = 2 * occ [0,0,1] w + occ [0,1] w := by
  induction w using List.reverseRecOn with
  | nil => simp [total, occ]
  | append_singleton w b ih =>
    have h1 : occ [1] (w ++ [b]) = occ [1] w + if 1 = b then 1 else 0 :=
      by simpa only [List.nil_append, occ] using occ_snoc [] w 1 b
    have h01 : occ [0,1] (w ++ [b]) = occ [0,1] w + if 1 = b then occ [0] w else 0 :=
      occ_snoc [0] w 1 b
    have h001 : occ [0,0,1] (w ++ [b]) = occ [0,0,1] w + if 1 = b then occ [0,0] w else 0 :=
      occ_snoc [0,0] w 1 b
    have h011 : occ [0,1,1] (w ++ [b]) = occ [0,1,1] w + if 1 = b then occ [0,1] w else 0 :=
      occ_snoc [0,1] w 1 b
    simp only [total_snoc, h1, h01, h001, h011]
    by_cases hb : 1 = b
    · have h00 := shuffle_two 0 0 w
      rw [← pow_two, ite_eq_left rfl] at h00
      simp only [ite_eq_left hb, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    · simpa only [ite_eq_right hb, Nat.add_zero] using ih

private theorem total_eq {w : Bits} {r N : ℕ} {P : ℕ → ℕ} (hw : Ranks w r N P)
    (f : ℕ → ℕ → ℕ) : total w f = ∑ i ∈ range r, f i (P i) := by
  unfold total
  rw [hw.2.1]
  apply sum_congr rfl
  intro i hi
  rw [hw.2.2 i (mem_range.mp hi)]

theorem moments_iff {v w : Bits} {r N : ℕ} {P Q : ℕ → ℕ} (hv : Ranks v r N P)
    (hw : Ranks w r N Q) : Equivalent 3 v w ↔ Moments r P Q := by
  have iv := rank_identities v
  have iw := rank_identities w
  simp only [total_eq hv, hv.2.1] at iv
  simp only [total_eq hw, hw.2.1] at iw
  unfold Moments
  constructor
  · intro h
    rw [h [0,1] (by decide), h [0,0,1] (by decide), h [0,1,1] (by decide)] at iv
    omega
  · intro h
    have hp : occ [0,1] v = occ [0,1] w := by omega
    rw [hp] at iv
    refine binary_equivalent ?_ (hv.1.trans hw.1.symm) hp (by omega) (by omega)
    rw [word_length, word_length, hv.1, hw.1, hv.2.1, hw.2.1]

end BinomialRows.Cubic
