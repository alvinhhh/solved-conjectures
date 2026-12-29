import HallTree

/-! An arbitrary root value and one increment in the specified subgroup
on each edge determine a compatible labelling of all words. -/

namespace HallShift.Tree

open scoped Classical

variable {P : Type} [AddCommGroup P] {n p : ℕ} [NeZero p]
    (K : Fin n → AddSubgroup P)

def Respects (b : Word n p → P) : Prop :=
  ∀ i x y, Before id i x y → b x - b y ∈ K i

abbrev Increments (p : ℕ) [NeZero p] (K : Fin n → AddSubgroup P) :=
  ∀ i : Fin n, Edge p i → K i

def term (D : Increments p K) (i : Fin n) (x : Word n p) : P :=
  if h : x i ≠ 0 then (D i (low i x,⟨x i,h⟩)).val else 0

def label (r : P) (D : Increments p K) (x : Word n p) : P :=
  r + ∑ i : Fin n, term K D i x

theorem term_mem (D : Increments p K) (i : Fin n) (x : Word n p) :
    term K D i x ∈ K i := by
  unfold term
  split
  · exact Subtype.property _
  · exact (K i).zero_mem

theorem term_eq (D : Increments p K) {i : Fin n} {x y : Word n p}
    (h : ∀ j, j ≤ i → x j = y j) : term K D i x = term K D i y := by
  have e : low i x = low i y := by
    funext j
    exact h ⟨j.val,j.isLt.trans i.isLt⟩ (le_of_lt (show
      (⟨j.val,j.isLt.trans i.isLt⟩ : Fin n) < i from j.isLt))
  unfold term
  simp only [e,h i le_rfl]

theorem valid (mono : Antitone K) (r : P) (D : Increments p K) :
    Respects K (label K r D) := by
  intro i x y h
  rw [label,label,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro j _
  rcases lt_or_ge j i with lt | ge
  · rw [term_eq K D (i := j) (x := x) (y := y) (fun k hk => h k (lt_of_le_of_lt hk lt)),sub_self]
    exact (K i).zero_mem
  · exact mono ge ((K j).sub_mem (term_mem _ _ _ _) (term_mem _ _ _ _))

theorem root (r : P) (D : Increments p K) : label K r D 0 = r := by
  simp [label,term]

theorem increment (r : P) (D : Increments p K) (i : Fin n) (s : Edge p i) :
    label K r D (node i s) - label K r D (trim i.val (node i s)) = (D i s).val := by
  rw [label,label,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · have nz : node i s i ≠ 0 := (node_digit i s).symm ▸ s.2.property
    have z : trim i.val (node i s) i = 0 := by simp [trim]
    rw [term,dite_eq_left nz,term,dite_eq_right (not_not.mpr z),sub_zero]
    apply congrArg Subtype.val
    apply congrArg (D i)
    exact Prod.ext (node_low i s) (Subtype.ext (node_digit i s))
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · apply sub_eq_zero.mpr
      apply term_eq
      intro k hk
      exact (ite_eq_left (show k.val < i.val from lt_of_le_of_lt hk lt)).symm
    · have lt : ¬ j.val < i.val := not_lt.mpr (show i.val ≤ j.val from gt.le)
      simp [term,trim,node,lt,ne.symm]
  · simp

end HallShift.Tree
