import AverageUpper
import AveragePairs

/-! Exact values for the sparse pair range and both exceptional row counts. -/
noncomputable section
namespace Transport.Average
open Finset
variable {m n : ℕ}

theorem pair_upper (hm : 1 ≤ m) (hmn : m ≤ n) : 2 * D m n ≤ m*(m-1) := by
  have h := all_lines hm hmn (h := 1) (by decide)
  norm_num [line] at h
  have hr : 2*(D m n:ℝ) ≤ (m:ℝ)*(m-1) := by linarith
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm] at hr
  exact_mod_cast hr

theorem D_one (hn : 1 ≤ n) : D 1 n = 0 := by
  have := pair_upper (by decide) hn
  omega

theorem D_two (hn : 2 ≤ n) : D 2 n = n % 2 := by
  have hu := pair_upper (by decide) hn
  by_cases ho : n % 2 = 1
  · have := odd_le_D hn ho
    omega
  obtain ⟨A,B,tA,tB,c,p,hA,hB,hr,hp,he⟩ := (exact_D (by decide) hn).1
  have h : edges p ≤ ∑ _i : A, maximumDegree 2 n := by
    rw [edges_eq]
    exact sum_le_sum fun i _ => upper 2 n (by decide) hn _ ⟨A,B,tA,tB,c,p,i,hA,hB,hr,hp,rfl⟩
  simp only [he,sum_const,card_univ,hA,smul_eq_mul,maximumDegree,ite_eq_right (by decide : ¬2 = 1)] at h
  omega

theorem D_pair (hm : 3 ≤ m) (hn : m*(m-1) ≤ 2*n) : D m n = m*(m-1)/2 := by
  have h := Nat.mul_le_mul_left m (by omega : 2 ≤ m-1)
  have hu := pair_upper (by omega : 1 ≤ m) (by omega : m ≤ n)
  have hl := pair_le_D hm hn
  have hc := pair_card (by omega : 1 ≤ m)
  omega

theorem D_eq_U (hm : 3 ≤ m) (hn : m*(m-1) ≤ 2*n) : (D m n : ℝ) = U m n := by
  have h := Nat.mul_le_mul_left m (by omega : 2 ≤ m-1)
  have hm' : 1 ≤ m := by omega
  have hc := pair_card hm'
  have hd := D_pair hm hn
  have he : 2 * D m n = m*(m-1) := by omega
  have hr : 2*(D m n:ℝ) = (m:ℝ)*(m-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm']
    exact_mod_cast he
  rw [U_eq_line hm' (by omega : 0 < n) (by decide : 1 ≤ 1) (by simp) (by simpa using hn)]
  norm_num [line]
  linarith

def means (m n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
      (c p : A → B → ℝ), Fintype.card A = m ∧ Fintype.card B = n ∧
      Rectangles c ∧ Minimizes c p ∧
      z = ((∑ i, (degree p i : ℝ)) / m, (∑ j, (colDegree p j : ℝ)) / n)}

theorem exact_means (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsGreatest (means m n) ((n:ℝ)/m + (D m n:ℝ)/m, 1 + (D m n:ℝ)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := exact_D hm hmn
  rw [← add_div, ← div_self hn.ne', ← add_div, ← Nat.cast_add]
  constructor
  · obtain ⟨A,B,tA,tB,c,p,hA,hB,hr,ho,he⟩ := h.1
    refine ⟨A,B,tA,tB,c,p,hA,hB,hr,ho,?_⟩
    rw [← he, ← Nat.cast_sum, ← Nat.cast_sum, ← edges_eq]
    rfl
  · rintro _ ⟨A,B,tA,tB,c,p,hA,hB,hr,ho,rfl⟩
    have he : edges p ≤ n + D m n := h.2 ⟨A,B,tA,tB,c,p,hA,hB,hr,ho,rfl⟩
    have hr' : (edges p : ℝ) ≤ ↑(n + D m n) := by exact_mod_cast he
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← edges_eq]
    exact ⟨div_le_div_of_nonneg_right hr' (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right hr' hn.le⟩

end Transport.Average
