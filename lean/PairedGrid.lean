import PairedDensity
import Mathlib.Tactic.SplitIfs

/-!
An explicit TP₂ density on nine adjacent unit squares. No TP₂ probability
density can have the mixed tail of the maximum and minimum from two draws.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PairedDensity

def bucket (x : ℝ) : Fin 5 :=
  if x ≤ 0 then 0 else if x ≤ 1 then 1 else if x ≤ 2 then 2 else if x ≤ 3 then 3 else 4

def entry (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 1, 1 => 20
  | 1, 2 => 5
  | 1, 3 => 25
  | 2, 1 => 1
  | 2, 2 => 1
  | 2, 3 => 5
  | 3, 1 => 1
  | 3, 2 => 1
  | 3, 3 => 20
  | _, _ => 0

def board (z : ℝ × ℝ) : ℝ≥0∞ :=
  (entry (bucket z.1) (bucket z.2) : ℝ≥0∞) * (79 : ℝ≥0∞)⁻¹

private theorem bucket_mono : Monotone bucket := by
  intro x y h
  unfold bucket
  split_ifs <;> first | decide | linarith

private theorem bucket_measurable : Measurable bucket := by
  unfold bucket
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)))

set_option maxHeartbeats 800000 in
private theorem all_minors :
    ∀ i j k l : Fin 5, i ≤ j → k ≤ l → entry i l * entry j k ≤ entry i k * entry j l := by
  decide

theorem board_tp : TP board := by
  intro x x' y y' hx hy
  have h := all_minors _ _ _ _ (bucket_mono hx) (bucket_mono hy)
  have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr h
  rw [Nat.cast_mul, Nat.cast_mul] at hc
  unfold board
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (79 : ℝ≥0∞)⁻¹]
  exact mul_le_mul_left hc _

private def total (is : List (Fin 5)) (h : Fin 5 → ℕ) : ℕ := (is.map h).sum

private def Profile (S : Set ℝ) (is : List (Fin 5)) : Prop :=
  ∀ h : Fin 5 → ℕ, h 0 = 0 → h 4 = 0 → ∀ c : ℝ≥0∞,
    (∫⁻ x in S, (h (bucket x) : ℝ≥0∞) * c) = (total is h : ℝ≥0∞) * c

private theorem combine {A B : Set ℝ} {is js : List (Fin 5)}
    (p : Profile A is) (q : Profile B js) (m : MeasurableSet B) (d : Disjoint A B) :
    Profile (A ∪ B) (is ++ js) := by
  intro h h0 h4 c
  rw [lintegral_union m d, p h h0 h4 c, q h h0 h4 c]
  simp only [total, List.map_append, List.sum_append, Nat.cast_add, add_mul]

private theorem strip (a b : ℝ) (j : Fin 5) (hl : b-a = 1)
    (hj : ∀ x ∈ Ioc a b, bucket x = j) : Profile (Ioc a b) [j] := by
  intro h _ _ c
  have e : EqOn (fun x => (h (bucket x) : ℝ≥0∞) * c)
      (fun _ => (h j : ℝ≥0∞) * c) (Ioc a b) := by
    intro x hx
    simp only [hj x hx]
  rw [setLIntegral_congr_fun measurableSet_Ioc e, setLIntegral_const, Real.volume_Ioc, hl]
  simp [total]

private theorem cell1 : Profile (Ioc 0 1) [1] := by
  apply strip 0 1 1 (by norm_num)
  rintro x ⟨hx, hx'⟩
  simp [bucket, not_le.mpr hx, hx']

private theorem cell2 : Profile (Ioc 1 2) [2] := by
  apply strip 1 2 2 (by norm_num)
  rintro x ⟨hx, hx'⟩
  simp [bucket, not_le.mpr hx, hx', show ¬ x ≤ 0 by linarith]

private theorem cell3 : Profile (Ioc 2 3) [3] := by
  apply strip 2 3 3 (by norm_num)
  rintro x ⟨hx, hx'⟩
  simp [bucket, not_le.mpr hx, hx', show ¬ x ≤ 0 by linarith, show ¬ x ≤ 1 by linarith]

private theorem cut0 : Profile (Iic 0) [] := by
  intro h h0 _ c
  have e : EqOn (fun x => (h (bucket x) : ℝ≥0∞) * c) (fun _ => 0) (Iic 0) := by
    intro x hx
    simp [bucket, mem_Iic.mp hx, h0]
  rw [setLIntegral_congr_fun measurableSet_Iic e]
  simp [total]

private theorem end3 : Profile (Ioi 3) [] := by
  intro h _ h4 c
  have e : EqOn (fun x => (h (bucket x) : ℝ≥0∞) * c) (fun _ => 0) (Ioi 3) := by
    intro x hx
    have hh := mem_Ioi.mp hx
    simp [bucket, h4, not_le.mpr hh, show ¬ x ≤ 0 by linarith,
      show ¬ x ≤ 1 by linarith, show ¬ x ≤ 2 by linarith]
  rw [setLIntegral_congr_fun measurableSet_Ioi e]
  simp [total]

private theorem next_left {a b : ℝ} (hab : a ≤ b) {is : List (Fin 5)} {i : Fin 5}
    (p : Profile (Iic a) is) (q : Profile (Ioc a b) [i]) : Profile (Iic b) (is ++ [i]) := by
  rw [← Iic_union_Ioc_eq_Iic hab]
  exact combine p q measurableSet_Ioc (disjoint_left.mpr fun _ h k => (not_lt_of_ge h) k.1)

private theorem next_right {a b : ℝ} (hab : a ≤ b) {js : List (Fin 5)} {i : Fin 5}
    (p : Profile (Ioc a b) [i]) (q : Profile (Ioi b) js) : Profile (Ioi a) (i :: js) := by
  rw [← Ioc_union_Ioi_eq_Ioi hab]
  exact combine p q measurableSet_Ioi (disjoint_left.mpr fun _ h k => (not_lt_of_ge h.2) k)

private theorem cut1 : Profile (Iic 1) [1] := next_left (by norm_num) cut0 cell1
private theorem cut2 : Profile (Iic 2) [1,2] := next_left (by norm_num) cut1 cell2
private theorem cut3 : Profile (Iic 3) [1,2,3] := next_left (by norm_num) cut2 cell3
private theorem end2 : Profile (Ioi 2) [3] := next_right (by norm_num) cell3 end3
private theorem end1 : Profile (Ioi 1) [2,3] := next_right (by norm_num) cell2 end2
private theorem end0 : Profile (Ioi 0) [1,2,3] := next_right (by norm_num) cell1 end1

private theorem whole : Profile univ [1,2,3] := by
  have p := combine cut3 end3 measurableSet_Ioi
    (disjoint_left.mpr fun _ h k => (not_lt_of_ge (mem_Iic.mp h)) (mem_Ioi.mp k))
  rwa [Iic_union_Ioi, List.append_nil] at p

private theorem raw_mass {A B : Set ℝ} {is js : List (Fin 5)}
    (p : Profile A is) (q : Profile B js) :
    mass board A B = (total is (fun i => total js (entry i)) : ℝ≥0∞) * (79 : ℝ≥0∞)⁻¹ := by
  have right : ∀ i : Fin 5, entry i 0 = 0 ∧ entry i 4 = 0 := by decide
  have left : total js (entry 0) = 0 ∧ total js (entry 4) = 0 := by
    clear q
    induction js with
    | nil => simp [total]
    | cons j js ih =>
      constructor
      · simpa only [total, List.map_cons, List.sum_cons, show entry 0 j = 0 by rfl, zero_add]
          using ih.1
      · simpa only [total, List.map_cons, List.sum_cons, show entry 4 j = 0 by rfl, zero_add]
          using ih.2
  unfold mass board
  have v (i : Fin 5) := q (entry i) (right i).1 (right i).2 (79 : ℝ≥0∞)⁻¹
  simp_rw [v]
  exact p (fun i => total js (entry i)) left.1 left.2 _

set_option maxHeartbeats 650000 in
theorem board_density : Density board := by
  constructor
  · let g : Fin 5 × Fin 5 → ℝ≥0∞ :=
      fun z => (entry z.1 z.2 : ℝ≥0∞) * (79 : ℝ≥0∞)⁻¹
    have hb : Measurable (fun z : ℝ × ℝ => (bucket z.1, bucket z.2)) :=
      (bucket_measurable.comp measurable_fst).prodMk (bucket_measurable.comp measurable_snd)
    change Measurable (g ∘ fun z : ℝ × ℝ => (bucket z.1, bucket z.2))
    exact (measurable_of_finite g).comp hb
  · rw [raw_mass whole whole, show total [1,2,3] (fun i => total [1,2,3] (entry i)) = 79 by decide]
    apply ENNReal.mul_inv_cancel <;> norm_num

private theorem eval_tail {a b : ℝ} {is js : List (Fin 5)}
    (p : Profile (Iic a) is) (q : Profile (Ioi b) js) :
    tail board a b = (total is (fun i => total js (entry i)) : ℝ) / 79 := by
  unfold tail
  rw [raw_mass p q, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num [div_eq_mul_inv]

theorem obstruction :
    ∃ f : ℝ × ℝ → ℝ≥0∞, Density f ∧ TP f ∧
      ¬ ∃ g : ℝ × ℝ → ℝ≥0∞, Density g ∧ TP g ∧
        ∀ x y : ℝ, tail g x y = (tail f x y)^2 := by
  refine ⟨board, board_density, board_tp, ?_⟩
  rintro ⟨g, hg, hp, h⟩
  have bad := increment_inequality hg hp (show (1 : ℝ) ≤ 2 by norm_num)
    (show (2 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)
  norm_num [increment, h, eval_tail cut1 end0, eval_tail cut1 end1, eval_tail cut1 end2,
    eval_tail cut2 end0, eval_tail cut2 end1, eval_tail cut2 end2, eval_tail cut3 end0,
    eval_tail cut3 end1, eval_tail cut3 end2, total, entry] at bad

#print axioms bucket
#print axioms entry
#print axioms board
#print axioms board_tp
#print axioms board_density
#print axioms obstruction
end PairedDensity
