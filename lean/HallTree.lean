import HallDual

/-! A rooted tree on digit strings. To find the parent, replace the
highest nonzero digit by zero. Each edge has a free lower string and a
nonzero final digit. -/

namespace HallShift.Tree

variable {n p : ℕ} [NeZero p]

abbrev Word (n p : ℕ) := Fin n → Fin p
abbrev Edge (p : ℕ) [NeZero p] (i : Fin n) := Word i.val p × {c : Fin p // c ≠ 0}

def trim (k : ℕ) (x : Word n p) : Word n p :=
  fun j => if j.val < k then x j else 0

def low (i : Fin n) (x : Word n p) : Word i.val p :=
  fun j => x ⟨j.val,j.isLt.trans i.isLt⟩

def node (i : Fin n) (s : Edge p i) : Word n p :=
  fun j => if h : j.val < i.val then s.1 ⟨j.val,h⟩ else if i = j then s.2.val else 0

theorem trim_before (x : Word n p) (i : Fin n) :
    Before id i (trim (i.val+1) x) (trim i.val x) := by
  intro j h
  have lt : j.val < i.val := h
  simp [trim,lt,lt.trans (Nat.lt_succ_self _)]

theorem trim_zero (x : Word n p) (i : Fin n) (h : x i = 0) :
    trim (i.val+1) x = trim i.val x := by
  funext j
  by_cases l : j.val < i.val
  · exact trim_before x i j l
  by_cases e : j = i
  · subst j
    simp [trim,h]
  · have t : ¬j.val < i.val+1 := fun g => e (Fin.ext (le_antisymm
      (Nat.lt_succ_iff.mp g) (le_of_not_gt l)))
    simp [trim,t,l]

theorem node_edges (i : Fin n) (x : Word n p) (h : x i ≠ 0) :
    node i (low i x,⟨x i,h⟩) = trim (i.val+1) x := by
  funext j
  by_cases l : j.val < i.val
  · simp [node,low,trim,l,l.trans (Nat.lt_succ_self _)]
  by_cases e : i = j
  · subst j
    simp [node,trim]
  · have t : ¬j.val < i.val+1 := fun g => e (Fin.ext (le_antisymm
      (le_of_not_gt l) (Nat.lt_succ_iff.mp g)))
    simp [node,trim,l,e,t]

theorem node_low (i : Fin n) (s : Edge p i) : low i (node i s) = s.1 := by
  funext j
  simp [low,node,j.isLt]

theorem node_digit (i : Fin n) (s : Edge p i) : node i s i = s.2.val := by
  simp [node]

theorem trimmed (i : Fin n) (x : Word n p) :
    trim i.val (trim (i.val+1) x) = trim i.val x := by
  funext j
  by_cases l : j.val < i.val
  · simp [trim,l,l.trans (Nat.lt_succ_self _)]
  · simp [trim,l]

theorem edge_size (i : Fin n) : Fintype.card (Edge p i) = p^i.val * (p-1) := by
  have c : Fintype.card {d : Fin p // d ≠ 0} = p - 1 := by
    rw [Fintype.card_subtype_compl (fun d : Fin p => d = 0),
      Fintype.card_fin,Fintype.card_subtype_eq]
  unfold Edge Word
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,c]

end HallShift.Tree
