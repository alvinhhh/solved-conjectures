import SpectralExt

/-!
# Counts on intervals of eighth powers

The scale is `t⁸ ≤ n ≤ 2t⁸`. Thus `t²` has the scale of the clique and path,
and the error tolerances `C/t¹²` and `C/t¹⁰` have the scales of the sum and
maximum estimates. One integer `C` majorizes all the constants.
-/

namespace ExtremalPair
open Finset

/-- The sum estimates on a finite set of candidate orders. -/
def SumBlock (s : Finset ℕ) (C t : ℕ) : Prop :=
  ∃ (m : ℕ → ℕ) (g : ℕ → ℝ),
    (∀ n ∈ s, t ^ 8 ≤ n ∧ n ≤ 2 * t ^ 8 ∧ m n ≤ C * t ^ 2 ∧ m n % 2 = n % 2) ∧
    (∀ n ∈ s, ∀ j ∈ s,
      g (m n) + 2 * (m n : ℝ) / n ≤ g (m j) + 2 * (m j : ℝ) / n + C / (t : ℝ) ^ 12)

/-- The maximum estimates on a finite set of candidate orders. -/
def MaximumBlock (s : Finset ℕ) (C t : ℕ) : Prop :=
  ∃ (m l : ℕ → ℕ) (Λ : ℕ → ℕ → ℝ),
    (∀ n ∈ s, t ^ 8 ≤ n ∧ n ≤ 2 * t ^ 8 ∧ t ^ 2 < C * m n ∧
      m n ≤ C * t ^ 2 ∧ l n ≤ m n) ∧
    (∀ n ∈ s, |2 * (m n : ℝ) / n - Λ (m n) (l n)| ≤ C / (t : ℝ) ^ 10) ∧
    (∀ n ∈ s, 4 * (m n : ℝ) ^ 3 ≤
      27 * l n * ((m n : ℝ) - l n) ^ 2 + C * (m n : ℝ) ^ 2)

/-- The parity obstruction leaves at most half the interval, up to an error of order `t⁶`. -/
theorem sum_block_count
    {s : Finset ℕ} {C t : ℕ} (ht : 0 < t) (hs : SumBlock s C t) :
    2 * s.card ≤ t ^ 8 + 1 + (4 * C + 1) * (C + 1) * t ^ 6 := by
  obtain ⟨m, g, hb, hc⟩ := hs
  have hd : (C : ℝ) / (t : ℝ) ^ 12 * ((↑(2 * t ^ 8 : ℕ) : ℝ) ^ 2) <
      (↑(4 * C * t ^ 4 + 1 : ℕ) : ℝ) := by
    push_cast
    rw [show (C : ℝ) / (t : ℝ) ^ 12 * (2 * (t : ℝ) ^ 8) ^ 2 =
      4 * (C : ℝ) * (t : ℝ) ^ 4 by field_simp; ring]
    exact lt_add_one _
  have hodd : (4 * C * t ^ 4 + 1) % 2 = 1 := by
    rw [mul_assoc]
    omega
  have h := sum_count s m g (t ^ 8) (2 * t ^ 8) (C * t ^ 2) (4 * C * t ^ 4 + 1)
    (C / (t : ℝ) ^ 12) (by positivity) hd hodd
    (fun n hn => ⟨(show 0 < t ^ 8 by positivity).trans_le (hb n hn).1, hb n hn⟩) hc
  rw [show 2 * t ^ 8 + 1 - t ^ 8 = t ^ 8 + 1 by omega] at h
  apply h.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (4 * C + 1) * t ^ 4 * ((C + 1) * t ^ 2) := by
      apply Nat.mul_le_mul
      · rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left (show 0 < t ^ 4 by positivity) _
      · rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left (show 0 < t ^ 2 by positivity) _
    _ = _ := by ring

/-- The maximum estimates leave at most order `t⁷` candidates. -/
theorem maximum_block_count
    {s : Finset ℕ} {C t : ℕ} (hC : 0 < C) (ht : 0 < t) (hs : MaximumBlock s C t) :
    s.card ≤ 4 * C ^ 3 * (2 * C + 1) * t ^ 7 := by
  obtain ⟨m, l, Λ, hb, hc, hp⟩ := hs
  let a := t ^ 2 / C + 1
  have ha : t ^ 2 < C * a := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self _)
  have hd : (C : ℝ) / (t : ℝ) ^ 10 * ((↑(2 * t ^ 8 : ℕ) : ℝ) ^ 2) <
      (a : ℝ) * (↑(4 * C ^ 2 * t ^ 4 : ℕ) : ℝ) := by
    push_cast
    have har : (t : ℝ) ^ 2 < (C : ℝ) * a := by exact_mod_cast ha
    calc
      _ = (t : ℝ) ^ 2 * (4 * C * (t : ℝ) ^ 4) := by field_simp; ring
      _ < (C : ℝ) * a * (4 * C * (t : ℝ) ^ 4) :=
        mul_lt_mul_of_pos_right har (by positivity)
      _ = _ := by ring
  have h := maximum_count s m l Λ (2 * t ^ 8) a (C * t ^ 2) (C * t) (4 * C ^ 2 * t ^ 4)
    (C / (t : ℝ) ^ 10) C (Nat.succ_pos _) (by positivity) hd (by positivity)
    (by push_cast; exact le_of_eq (by ring)) (by
      intro n hn
      obtain ⟨hlo, hhi, ham, hm, hl⟩ := hb n hn
      rw [Nat.mul_comm] at ham
      exact ⟨(show 0 < t ^ 8 by positivity).trans_le hlo, hhi,
        (Nat.div_lt_iff_lt_mul hC).mpr ham, hm, hl⟩) hc hp
  apply h.trans
  calc
    _ ≤ C * t ^ 2 * ((2 * C + 1) * t) * (4 * C ^ 2 * t ^ 4) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      exact Nat.add_le_add_left ht _
    _ = _ := by ring


/-- In a sufficiently large block some order belongs to neither candidate set. -/
theorem simultaneous_gap
    {s f : Finset ℕ} {C t : ℕ} (hC : 0 < C)
    (hsize : (4 * C + 1) * (C + 1) + 8 * C ^ 3 * (2 * C + 1) < t)
    (hs : SumBlock s C t) (hf : MaximumBlock f C t) :
    ∃ n : ℕ, t ^ 8 ≤ n ∧ n ≤ 2 * t ^ 8 ∧ n ∉ s ∧ n ∉ f := by
  have ht : 0 < t := by omega
  have hsum := sum_block_count ht hs
  have hmax := maximum_block_count hC ht hf
  have hlt : (4 * C + 1) * (C + 1) * t ^ 6 + 2 * (4 * C ^ 3 * (2 * C + 1) * t ^ 7)
      < t ^ 8 := by
    calc
      _ ≤ (4 * C + 1) * (C + 1) * t ^ 7 + 2 * (4 * C ^ 3 * (2 * C + 1) * t ^ 7) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))) _
      _ = ((4 * C + 1) * (C + 1) + 8 * C ^ 3 * (2 * C + 1)) * t ^ 7 := by ring
      _ < t * t ^ 7 := Nat.mul_lt_mul_of_pos_right hsize (by positivity)
      _ = t ^ 8 := by ring
  by_contra! h
  have hsub : Icc (t ^ 8) (2 * t ^ 8) ⊆ s ∪ f := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    exact mem_union.mpr (or_iff_not_imp_left.mpr (h n hlo hhi))
  have hall := (card_le_card hsub).trans (card_union_le s f)
  rw [Nat.card_Icc] at hall
  omega

/-- Given the two estimates on every sufficiently large block, the orders
excluded for both objectives are unbounded. -/
theorem unbounded_gaps
    (S F : ℕ → Prop) (C T : ℕ) (hC : 0 < C)
    (hblocks : ∀ t ≥ T, ∃ s f : Finset ℕ, SumBlock s C t ∧ MaximumBlock f C t ∧
      ∀ n, t ^ 8 ≤ n → n ≤ 2 * t ^ 8 → (S n → n ∈ s) ∧ (F n → n ∈ f)) :
    ∀ B : ℕ, ∃ n > B, ¬ S n ∧ ¬ F n := by
  intro B
  let t := (4 * C + 1) * (C + 1) + 8 * C ^ 3 * (2 * C + 1) + T + B + 1
  obtain ⟨s, f, hs, hf, hcov⟩ := hblocks t (by unfold t; omega)
  obtain ⟨n, hn, hn2, ns, nf⟩ := simultaneous_gap hC (by unfold t; omega) hs hf
  have hBt : B < t := by unfold t; omega
  have htn : t ≤ n := (Nat.le_self_pow (by decide : 8 ≠ 0) t).trans hn
  exact ⟨n, hBt.trans_le htn, fun h => ns ((hcov n hn hn2).1 h),
    fun h => nf ((hcov n hn hn2).2 h)⟩

end ExtremalPair

#print axioms ExtremalPair.SumBlock
#print axioms ExtremalPair.MaximumBlock
#print axioms ExtremalPair.sum_block_count
#print axioms ExtremalPair.maximum_block_count
#print axioms ExtremalPair.simultaneous_gap
#print axioms ExtremalPair.unbounded_gaps
