import AverageModel

/-! Pair counting and the lower envelope of the discrete linear bounds. -/
noncomputable section
namespace Transport.Average
open Finset
variable {A B : Type} [Fintype A] [Fintype B] {m n h : ℕ}

/-- Ordered source pairs belonging to different targets are disjoint. -/
theorem pair_count {p : A → B → ℝ} (hf : Free p) :
    (∑ j, colDegree p j * (colDegree p j - 1)) ≤ Fintype.card A * (Fintype.card A - 1) := by
  classical
  let T (j : B) := (univ.filter fun i => 0 < p i j).offDiag
  have dis : (↑(univ : Finset B) : Set B).PairwiseDisjoint T := by
    intro j _ k _ hjk
    apply disjoint_left.mpr
    rintro ⟨i,u⟩ hj hk
    simp only [T, mem_offDiag, mem_filter, mem_univ, true_and] at hj hk
    exact hf i u j k hj.2.2 hjk hj.1 hk.2.1 hk.1 hj.2.1
  have sub : univ.biUnion T ⊆ (univ : Finset A).offDiag := by
    apply biUnion_subset_iff_forall_subset.mpr
    exact fun j _ x hx => mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp hx).2.2⟩
  have H := card_le_card sub
  rw [card_biUnion dis] at H
  simpa only [T, colDegree, offDiag_card, card_univ, Nat.mul_sub, Nat.mul_one] using H

private theorem integer_bound (h k : ℕ) :
    2*h*k ≤ k*(k-1) + h*(h-1) + 2*h := by
  rw [Nat.mul_sub, Nat.mul_sub h h, Nat.mul_one, Nat.mul_one]
  have a := Nat.sub_add_cancel (Nat.le_mul_self k)
  have b := Nat.sub_add_cancel (Nat.le_mul_self h)
  rcases le_or_gt k h with he | he
  · nlinarith [sq_nonneg ((k:ℤ)-h)]
  · have hl : (0:ℤ) ≤ ((k:ℤ)-h)*(k-h-1:ℤ) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

theorem all_lines (hm : 1 ≤ m) (hmn : m ≤ n) (hh : 1 ≤ h) :
    (D m n : ℝ) ≤ line m n h := by
  obtain ⟨A,B,tA,tB,p,hA,hB,_,hf,he⟩ :=
    (supports_iff (by omega : 0 < n)).mp (exact_D hm hmn).1
  have H := sum_le_sum (s := univ) (fun (j : B) _ => integer_bound h (colDegree p j))
  rw [← mul_sum, ← edges, he, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    card_univ, hB, smul_eq_mul, smul_eq_mul] at H
  have C := pair_count hf
  rw [hA] at C
  have N : 2*h*D m n ≤ m*(m-1) + n*(h*(h-1)) := by
    rw [Nat.mul_add, mul_comm (2*h) n] at H
    omega
  have R : 2*(h:ℝ)*D m n ≤ (m:ℝ)*(m-1) + n*(h*(h-1:ℝ)) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm, ← Nat.cast_sub hh]
    exact_mod_cast N
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  unfold line
  field_simp
  linarith

theorem D_le_U (hm : 1 ≤ m) (hmn : m ≤ n) : (D m n : ℝ) ≤ U m n :=
  all_lines hm hmn (cut_spec m (by omega : 0 < n)).1

private theorem line_min (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hl : h*(h-1)*n ≤ m*(m-1)) (hu : m*(m-1) ≤ h*(h+1)*n)
    {k : ℕ} (hk : 1 ≤ k) : line m n h ≤ line m n k := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have kp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have sign : 0 ≤ ((k:ℝ)-h)*((h:ℝ)*k*n - (m:ℝ)*(m-1)) := by
    rcases lt_trichotomy h k with he | rfl | he
    · have H : m*(m-1) ≤ h*k*n :=
        hu.trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left h (by omega)))
      apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast he.le))
      apply sub_nonneg.mpr
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
      exact_mod_cast H
    · simp
    · have H : h*k*n ≤ m*(m-1) :=
        (Nat.mul_le_mul_right n (Nat.mul_le_mul_left h (by omega : k ≤ h-1))).trans hl
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast he.le))
      apply sub_nonpos.mpr
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
      exact_mod_cast H
  unfold line
  field_simp
  linarith

theorem U_le_line (hm : 1 ≤ m) (hn : 0 < n) (hh : 1 ≤ h) : U m n ≤ line m n h := by
  obtain ⟨a,b,c⟩ := cut_spec m hn
  exact line_min hm a b c hh

theorem U_eq_line (hm : 1 ≤ m) (hn : 0 < n) (hh : 1 ≤ h)
    (hl : h*(h-1)*n ≤ m*(m-1)) (hu : m*(m-1) ≤ h*(h+1)*n) : U m n = line m n h :=
  le_antisymm (U_le_line hm hn hh) (line_min hm hh hl hu (cut_spec m hn).1)

theorem U_pos (hm : 2 ≤ m) (hn : 0 < n) : 0 < U m n := by
  have hh : (1:ℝ) ≤ cut m n := by exact_mod_cast (cut_spec m hn).1
  have hp : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h0 := sub_nonneg.mpr hh
  have hm0 := sub_pos.mpr hp
  unfold U line
  positivity

theorem U_sq (hm : 1 ≤ m) (hn : 0 < n) : U m n ^ 2 ≤ n * ((m:ℝ)*(m-1)) := by
  obtain ⟨hh,hl,hu⟩ := cut_spec m hn
  let h := cut m n
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0:ℝ) < h := by linarith
  have lo : (h:ℝ)*(h-1)*n ≤ (m:ℝ)*(m-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm, ← Nat.cast_sub (show 1 ≤ h from hh)]
    exact_mod_cast hl
  have hi : (m:ℝ)*(m-1) ≤ (h:ℝ)*(h+1)*n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
    exact_mod_cast hu
  have eq : 2*(h:ℝ)*U m n = (h:ℝ)*(h-1)*n + (m:ℝ)*(m-1) := by
    change 2*(h:ℝ)*line m n h = _
    unfold line
    field_simp
  have a : ((h:ℝ)-1)*n ≤ U m n := by
    apply le_of_mul_le_mul_left _ h0
    linarith
  have b : U m n ≤ (h:ℝ)*n := by
    apply le_of_mul_le_mul_left _ h0
    linarith
  have hu0 : 0 ≤ U m n := (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg n)).trans a
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    congrArg (fun x : ℝ => n*x) eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu0]

end Transport.Average
