import FourDiag
import FourPair
import FourRect
import FourScalar
import FourSlices

/-! The upper bound, its attainment and integrality of every maximizer.
The last theorem uses unordered diagonals directly. -/

noncomputable section
namespace FourPerm

variable {d : ℕ} {A : X d → ℝ}

def bound (d : ℕ) : ℝ :=
  (8 : ℝ)^d * (3^d + 6 + 9 * (-1)^d) / 1536

theorem latin_poly (d : ℕ) : Poly (latin (d := d)) := by
  constructor
  · intro x
    unfold latin
    split <;> norm_num
  intro x i
  let r := ∑ j ∈ Finset.univ.erase i, x j
  have e (v : V) : (∑ j, Function.update x i v j) = r + v := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have f (v : V) : r + v = 0 ↔ v = r := by
    rw [← V_twice r]
    exact add_left_cancel_iff
  simp [latin, e, f]

theorem ordered_le (p : Poly A) :
    ordered A ≤ ∑ x, A x ^ 2 * score d (A x) := by
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun h _ => pair_bound A h)).trans
    (rect_bound p)
  simpa only [ordered, opposite_eq p] using h

theorem ordered_latin (d : ℕ) :
    ordered (latin (d := d)) = ∑ x : X d, latin x ^ 2 * score d (latin x) := by
  have h := (Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun h _ => pair_eq (d := d) h)).trans (rect_eq d)
  simpa only [ordered, opposite_eq (latin_poly d)] using h

theorem score_total (hd : 0 < d) (p : Poly A) :
    (∑ x, A x * score d 1) / 24 = bound d := by
  rw [← Finset.sum_mul, poly_sum hd p]
  exact score_formula d

theorem upper (hd : 2 ≤ d) (p : Poly A) : permanent A ≤ bound d := by
  have hd0 : 0 < d := by omega
  rw [permanent, ← score_total hd0 p]
  exact div_le_div_of_nonneg_right ((ordered_le p).trans
    (Finset.sum_le_sum fun x _ => score_bound hd (p.1 x) (poly_le hd0 p x))) (by norm_num)

theorem latin_exact (hd : 0 < d) : permanent (latin (d := d)) = bound d := by
  rw [permanent, ordered_latin, ← score_total hd (latin_poly d)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold latin
  split <;> norm_num

theorem binary (hd : 2 ≤ d) (p : Poly A) (heq : permanent A = bound d) (x : X d) :
    A x = 0 ∨ A x = 1 := by
  have hd0 : 0 < d := by omega
  rcases (p.1 x).eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases (poly_le hd0 p x).eq_or_lt with h' | h'
  · exact Or.inr h'
  have hs : (∑ y, A y ^ 2 * score d (A y)) < ∑ y, A y * score d 1 :=
    Finset.sum_lt_sum (fun y _ => score_bound hd (p.1 y) (poly_le hd0 p y))
      ⟨x, Finset.mem_univ x, score_strict hd h h'⟩
  have hlt : permanent A < bound d := by
    rw [permanent, ← score_total hd0 p]
    exact div_lt_div_of_pos_right ((ordered_le p).trans_lt hs) (by norm_num)
  exact (hlt.ne heq).elim

theorem maximum (hd : 2 ≤ d) :
    (Poly (latin (d := d)) ∧ (∑ S ∈ diagonals d, ∏ x ∈ S, latin x) = bound d) ∧
    ∀ A : X d → ℝ, Poly A →
      (∑ S ∈ diagonals d, ∏ x ∈ S, A x) ≤ bound d ∧
      ((∑ S ∈ diagonals d, ∏ x ∈ S, A x) = bound d → ∀ x, A x = 0 ∨ A x = 1) := by
  have hd0 : 0 < d := by omega
  refine ⟨⟨latin_poly d, (permanent_eq hd0 latin).symm.trans (latin_exact hd0)⟩, ?_⟩
  intro A p
  rw [← permanent_eq hd0]
  exact ⟨upper hd p, binary hd p⟩

end FourPerm

#print axioms FourPerm.bound
#print axioms FourPerm.latin_poly
#print axioms FourPerm.ordered_le
#print axioms FourPerm.ordered_latin
#print axioms FourPerm.score_total
#print axioms FourPerm.upper
#print axioms FourPerm.latin_exact
#print axioms FourPerm.binary
#print axioms FourPerm.maximum
