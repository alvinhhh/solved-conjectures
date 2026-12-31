import PopOrbit

/-! A surjective lattice homomorphism for which the maximum pop-stack
orbit size increases. The finite orders are given by principal ideals.
Rows and columns use the order of the labels in the proof. -/

namespace PopExample

open PopOrbit

def lattice {α : Type} (le : α → α → Prop) (inf sup : α → α → α) : Prop :=
  (∀ x, le x x) ∧
  (∀ x y, le x y → le y x → x = y) ∧
  (∀ x y z, le x y → le y z → le x z) ∧
  (∀ x y z, le z (inf x y) ↔ le z x ∧ le z y) ∧
  (∀ x y z, le (sup x y) z ↔ le x z ∧ le y z)

def quotient {α β : Type} (mi ma : α → α → α) (ni na : β → β → β) (q : α → β) : Prop :=
  (∀ y, ∃ x, q x = y) ∧
  (∀ x y, q (mi x y) = ni (q x) (q y)) ∧
  (∀ x y, q (ma x y) = na (q x) (q y))

def lowerCover {α : Type} (le : α → α → Prop) (y x : α) : Prop :=
  le y x ∧ y ≠ x ∧ ∀ z, le y z → le z x → z = y ∨ z = x

/-- The principal ideal of the output is exactly the set of common
lower bounds of the input and all its lower covers. -/
def popLaw {α : Type} (le : α → α → Prop) (p : α → α) : Prop :=
  ∀ x z, le z (p x) ↔ le z x ∧ ∀ y, lowerCover le y x → le z y

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

-- L in index order: 0, a, b, c, d0, d1, e, f0, f1, 1
def idealL (x : Fin 10) : List Nat :=
  match x.val with
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2]
  | 3 => [0, 3]
  | 4 => [0, 1, 2, 3, 4]
  | 5 => [0, 1, 2, 3, 4, 5]
  | 6 => [0, 1, 2, 6]
  | 7 => [0, 1, 2, 3, 4, 6, 7]
  | 8 => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def leL (x y : Fin 10) : Prop := x.val ∈ idealL y

def meetRowL (x : Fin 10) : List (Fin 10) :=
  match x.val with
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [0, 1, 1, 0, 1, 1, 1, 1, 1, 1]
  | 2 => [0, 1, 2, 0, 2, 2, 2, 2, 2, 2]
  | 3 => [0, 0, 0, 3, 3, 3, 0, 3, 3, 3]
  | 4 => [0, 1, 2, 3, 4, 4, 2, 4, 4, 4]
  | 5 => [0, 1, 2, 3, 4, 5, 2, 4, 5, 5]
  | 6 => [0, 1, 2, 0, 2, 2, 6, 6, 6, 6]
  | 7 => [0, 1, 2, 3, 4, 4, 6, 7, 7, 7]
  | 8 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 8]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def meetL (x y : Fin 10) : Fin 10 := (meetRowL x).getD y.val 0

def joinRowL (x : Fin 10) : List (Fin 10) :=
  match x.val with
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | 1 => [1, 1, 2, 4, 4, 5, 6, 7, 8, 9]
  | 2 => [2, 2, 2, 4, 4, 5, 6, 7, 8, 9]
  | 3 => [3, 4, 4, 3, 4, 5, 7, 7, 8, 9]
  | 4 => [4, 4, 4, 4, 4, 5, 7, 7, 8, 9]
  | 5 => [5, 5, 5, 5, 5, 5, 8, 8, 8, 9]
  | 6 => [6, 6, 6, 7, 7, 8, 6, 7, 8, 9]
  | 7 => [7, 7, 7, 7, 7, 8, 7, 7, 8, 9]
  | 8 => [8, 8, 8, 8, 8, 8, 8, 8, 8, 9]
  | _ => [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

def joinL (x y : Fin 10) : Fin 10 := (joinRowL x).getD y.val 0

def popL (x : Fin 10) : Fin 10 :=
  match x.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 4
  | 6 => 2
  | 7 => 2
  | 8 => 4
  | _ => 8

def orbitsL (x : Fin 10) : List (Fin 10) :=
  match x.val with
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [2, 1, 0]
  | 3 => [3, 0]
  | 4 => [4, 0]
  | 5 => [5, 4, 0]
  | 6 => [6, 2, 1, 0]
  | 7 => [7, 2, 1, 0]
  | 8 => [8, 4, 0]
  | _ => [9, 8, 4, 0]

theorem latticeL : lattice leL meetL joinL := by
  unfold lattice leL
  decide +kernel

theorem isPopL : popLaw leL popL := by
  unfold popLaw lowerCover leL
  decide +kernel

theorem maxL : maximum popL 4 :=
  of_table popL orbitsL 4 9 (by decide +kernel) rfl (by decide)

-- Q in index order: 0, a, b, c, d, e, f, 1
def idealQ (x : Fin 8) : List Nat :=
  match x.val with
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2]
  | 3 => [0, 3]
  | 4 => [0, 1, 2, 3, 4]
  | 5 => [0, 1, 2, 5]
  | 6 => [0, 1, 2, 3, 4, 5, 6]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7]

def leQ (x y : Fin 8) : Prop := x.val ∈ idealQ y

def meetRowQ (x : Fin 8) : List (Fin 8) :=
  match x.val with
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [0, 1, 1, 0, 1, 1, 1, 1]
  | 2 => [0, 1, 2, 0, 2, 2, 2, 2]
  | 3 => [0, 0, 0, 3, 3, 0, 3, 3]
  | 4 => [0, 1, 2, 3, 4, 2, 4, 4]
  | 5 => [0, 1, 2, 0, 2, 5, 5, 5]
  | 6 => [0, 1, 2, 3, 4, 5, 6, 6]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7]

def meetQ (x y : Fin 8) : Fin 8 := (meetRowQ x).getD y.val 0

def joinRowQ (x : Fin 8) : List (Fin 8) :=
  match x.val with
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | 1 => [1, 1, 2, 4, 4, 5, 6, 7]
  | 2 => [2, 2, 2, 4, 4, 5, 6, 7]
  | 3 => [3, 4, 4, 3, 4, 6, 6, 7]
  | 4 => [4, 4, 4, 4, 4, 6, 6, 7]
  | 5 => [5, 5, 5, 6, 6, 5, 6, 7]
  | 6 => [6, 6, 6, 6, 6, 6, 6, 7]
  | _ => [7, 7, 7, 7, 7, 7, 7, 7]

def joinQ (x y : Fin 8) : Fin 8 := (joinRowQ x).getD y.val 0

def popQ (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | _ => 6

def orbitsQ (x : Fin 8) : List (Fin 8) :=
  match x.val with
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [2, 1, 0]
  | 3 => [3, 0]
  | 4 => [4, 0]
  | 5 => [5, 2, 1, 0]
  | 6 => [6, 2, 1, 0]
  | _ => [7, 6, 2, 1, 0]

theorem latticeQ : lattice leQ meetQ joinQ := by
  unfold lattice leQ
  decide +kernel

theorem isPopQ : popLaw leQ popQ := by
  unfold popLaw lowerCover leQ
  decide +kernel

theorem maxQ : maximum popQ 5 :=
  of_table popQ orbitsQ 5 7 (by decide +kernel) rfl (by decide)

def project (x : Fin 10) : Fin 8 :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 6
  | _ => 7

theorem isQuotient : quotient meetL joinL meetQ joinQ project := by
  unfold quotient
  decide +kernel

theorem counterexample :
    lattice leL meetL joinL ∧ lattice leQ meetQ joinQ ∧
    quotient meetL joinL meetQ joinQ project ∧
    popLaw leL popL ∧ popLaw leQ popQ ∧
    maximum popL 4 ∧ maximum popQ 5 ∧ (4 : Nat) < 5 :=
  ⟨latticeL, latticeQ, isQuotient, isPopL, isPopQ, maxL, maxQ, by decide⟩

end PopExample
