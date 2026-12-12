import AverageModel
import Mathlib.Data.Finset.Max

/-! Strictly feasible weights for one column per pair, with additional private columns. -/
noncomputable section
namespace Transport.Average
open Finset
variable {m n : ℕ}

abbrev Pair (m : ℕ) := {x : Fin m × Fin m // x.1 < x.2}

private theorem pair_sum (f : Fin m → Fin m → ℝ) :
    (∑ b : Pair m, (f b.val.1 b.val.2 + f b.val.2 b.val.1)) =
    ∑ i, ∑ j, (f i j - if i = j then f i j else 0) := by
  let s := univ.filter fun x : Fin m × Fin m => x.1 < x.2
  have hs (x : Fin m × Fin m) : x ∈ s ↔ x.1 < x.2 := by simp [s]
  rw [← sum_subtype s hs (fun x => f x.1 x.2 + f x.2 x.1)]
  unfold s
  rw [sum_filter, Fintype.sum_prod_type]
  have split (i j : Fin m) :
      (if i < j then f i j + f j i else 0) =
      (if i < j then f i j else 0) + (if i < j then f j i else 0) := by
    split <;> simp
  simp only [split, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i < j then f j i else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,h.ne,not_lt_of_ge h.le]
  · simp
  · simp [h,h.ne',not_lt_of_ge h.le]

theorem pair_card (hm : 1 ≤ m) : 2 * Fintype.card (Pair m) = m * (m-1) := by
  have H := pair_sum (m := m) (fun _ _ => 1)
  simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at H
  have R : 2*(Fintype.card (Pair m) : ℝ) = (m:ℝ)*(m-1) := by linarith
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm] at R
  exact_mod_cast R

private theorem balanced (hm : 1 ≤ m) (r : ℕ) :
    ∃ p : Fin m → ℕ, (∑ i, p i) = r ∧ ∀ i j, p i ≤ p j + 1 := by
  induction r with
  | zero => exact ⟨fun _ => 0, by simp, fun _ _ => by simp⟩
  | succ r ih =>
    obtain ⟨p,hp,hb⟩ := ih
    have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
    obtain ⟨k,_,hk⟩ := exists_min_image univ p hu
    refine ⟨fun i => p i + if i = k then 1 else 0,?_,?_⟩
    · simp [sum_add_distrib,hp]
    · intro i j
      have := hk j (mem_univ _)
      have := hb i j
      dsimp only
      split_ifs <;> subst_vars <;> omega

private def w (p : Fin m → ℕ) (i j : Fin m) : ℝ := 1/2 + ((p j:ℝ) - p i)/m

private abbrev Col (p : Fin m → ℕ) := Pair m ⊕ (Σ i, Fin (p i))

private def mass (p : Fin m → ℕ) (i : Fin m) : Col p → ℝ
  | .inl b => (if b.val.1 = i then w p b.val.1 b.val.2 else 0) +
              (if b.val.2 = i then w p b.val.2 b.val.1 else 0)
  | .inr s => if s.1 = i then 1 else 0

private theorem row (hm : 1 ≤ m) (p : Fin m → ℕ) (i : Fin m) :
    ∑ j, mass p i j = (Fintype.card (Col p) : ℝ) / Fintype.card (Fin m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc : 2*(Fintype.card (Pair m):ℝ) = (m:ℝ)*(m-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
    exact_mod_cast pair_card hm
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [mass]
  rw [pair_sum (fun a b => if a = i then w p a b else 0)]
  have hpriv : (∑ a, ∑ _ : Fin (p a), if a = i then (1:ℝ) else 0) = p i := by
    rw [sum_eq_single i]
    · simp
    · intro a _ h
      simp [h]
    · simp
  rw [hpriv]
  simp only [sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_zero, Col, Fintype.card_sum, Fintype.card_sigma,
    Nat.cast_add, Nat.cast_sum]
  simp only [w, sum_add_distrib, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, sub_self, zero_mul, add_zero]
  field_simp
  linarith


private theorem positive_iff {p : Fin m → ℕ} (hw : ∀ i j, 0 < w p i j) (i : Fin m) (b : Pair m) :
    0 < mass p i (.inl b) ↔ b.val.1 = i ∨ b.val.2 = i := by
  simp only [mass]
  have := hw b.val.1 b.val.2
  have := hw b.val.2 b.val.1
  split_ifs <;> simp_all

private theorem endpoints {p : Fin m → ℕ} (hw : ∀ i j, 0 < w p i j)
    {i u : Fin m} (hi : i < u) (j : Col p)
    (ha : 0 < mass p i j) (hb : 0 < mass p u j) :
    j = .inl ⟨(i,u),hi⟩ := by
  rcases j with b | s
  · rw [positive_iff hw] at ha hb
    apply congrArg Sum.inl
    apply Subtype.ext
    have := b.property
    apply Prod.ext <;> simp only <;> omega
  · simp only [mass] at ha hb
    by_cases h : s.1 = i
    · have h' : s.1 ≠ u := by rw [h]; exact hi.ne
      simp [h'] at hb
    · simp [h] at ha

private theorem free {p : Fin m → ℕ} (hw : ∀ i j, 0 < w p i j) : Free (mass p) := by
  intro i u j k hi hj a b c d
  apply hj
  rcases hi.lt_or_gt with h | h
  · exact (endpoints hw h j a d).trans (endpoints hw h k c b).symm
  · exact (endpoints hw h j d a).trans (endpoints hw h k b c).symm

private theorem margins (hm : 1 ≤ m) {p : Fin m → ℕ} (hw : ∀ i j, 0 < w p i j) :
    Margins (mass p) := by
  refine ⟨?_,row hm p,?_⟩
  · rintro i (b | s)
    · simp only [mass]
      apply add_nonneg <;> split <;> first | exact (hw _ _).le | exact le_rfl
    · simp only [mass]
      split <;> norm_num
  · rintro (b | s)
    · simp [mass,sum_add_distrib,w]
      ring
    · simp [mass]

private theorem count {p : Fin m → ℕ} (hw : ∀ i j, 0 < w p i j) :
    edges (mass p) = Fintype.card (Col p) + Fintype.card (Pair m) := by
  have hp (b : Pair m) : colDegree (mass p) (.inl b) = 2 := by
    have ht : (univ.filter fun i => 0 < mass p i (.inl b)) = {b.val.1,b.val.2} := by
      ext i
      simp [positive_iff hw, eq_comm]
    rw [colDegree,ht,card_pair b.property.ne]
  have hs (s : Σ i, Fin (p i)) : colDegree (mass p) (.inr s) = 1 := by
    have ht : (univ.filter fun i => 0 < mass p i (.inr s)) = {s.1} := by
      apply Finset.ext
      intro i
      rw [Finset.mem_filter, Finset.mem_singleton, mass]
      by_cases h : s.1 = i
      · rw [ite_eq_left h]
        simp [h]
      · rw [ite_eq_right h]
        simp [Ne.symm h]
    rw [colDegree,ht,card_singleton]
  rw [edges,Fintype.sum_sum_type]
  simp only [hp,hs,sum_const,card_univ,smul_eq_mul,Col,Fintype.card_sum]
  omega


private theorem realize (hm : 1 ≤ m) (hmn : m ≤ n) (p : Fin m → ℕ)
    (hs : Fintype.card (Pair m) + ∑ i, p i = n) (hw : ∀ i j, 0 < w p i j) :
    Fintype.card (Pair m) ≤ D m n := by
  have hc : Fintype.card (Col p) = n := by simpa [Col] using hs
  have h := le_D hm hmn (Fintype.card_fin _) hc (margins hm hw) (free hw)
  rw [count hw,hc] at h
  omega

theorem pair_le_D (hm : 3 ≤ m) (hn : m*(m-1) ≤ 2*n) :
    Fintype.card (Pair m) ≤ D m n := by
  have hm' : 1 ≤ m := by omega
  have hc := pair_card hm'
  have hmn : m ≤ n := by
    have h := Nat.mul_le_mul_left m (by omega : 2 ≤ m-1)
    omega
  obtain ⟨p,hs,hb⟩ := balanced hm' (n - Fintype.card (Pair m))
  apply realize hm' hmn p (by omega)
  intro i j
  have hp : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (0:ℝ) < m := by linarith
  have h : (p i:ℝ) ≤ p j + 1 := by exact_mod_cast hb i j
  unfold w
  field_simp
  linarith

theorem odd_le_D (hn : 2 ≤ n) (ho : n % 2 = 1) : 1 ≤ D 2 n := by
  have hc := pair_card (m := 2) (by decide)
  have h : Fintype.card (Pair 2) = 1 := by omega
  rw [← h]
  refine realize (by decide) hn (fun _ => n / 2) ?_ ?_
  · simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  · intro i j
    norm_num [w]

end Transport.Average
