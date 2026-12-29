import RankAxioms
import Mathlib.Data.Fintype.Option

/-! The same rectangular array certifies the sizes of both committees.
In an ordinary cell, exchanging the column with the first row index
partitions the ordinary voters among the second committee. -/

set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open RankCuts Finset

abbrev Row (s : ℕ) := Column × Fin (36*s)
abbrev Spot (s : ℕ) := Option ((Column × Fin (3*s)) ⊕ Fin (2*s))
abbrev Voter (s : ℕ) := Row s × Spot s
abbrev Zone := Option (Option Column)
abbrev Kind := Column ⊕ Bool
abbrev Choice (s : ℕ) := Zone → Finset (Voter s)
abbrev Test (s : ℕ) := Kind × Choice s
abbrev Core (s : ℕ) := Row s ⊕ (Row s ⊕ Test s)

def block (s : ℕ) := Fintype.card (Test s)

def stage : Cut → ℕ
  | .B => 0
  | .D => 1
  | .E => 2

def finish (s : ℕ) := 2 + 3 * block s
def limit (s : ℕ) (r : Cut) := 2 + (stage r + 1) * block s

abbrev Name (s : ℕ) := Core s ⊕ (Voter s × Fin (finish s + 1))
abbrev Poll (s : ℕ) := Profile (Voter s) (Name s)

variable {s : ℕ}

/-- Pool, Z, and the nine ordinary columns, respectively. -/
def place : Spot s → Zone
  | none => none
  | some (.inr _) => some none
  | some (.inl (i,_)) => some (some i)

def zone (v : Voter s) := place v.2

def rotate : Voter s → Voter s
  | ((i,b),some (.inl (j,x))) => ((j,b),some (.inl (i,x)))
  | v => v

def dest (v : Voter s) : Row s := (rotate v).1

def rowName (r : Row s) : Name s := .inl (.inl r)
def nextName (r : Row s) : Name s := .inl (.inr (.inl r))
def testName (t : Test s) : Name s := .inl (.inr (.inr t))

def family : Kind → Family
  | .inl i => .B i
  | .inr false => .D
  | .inr true => .E

def category : Name s → Family
  | .inl (.inl _) => .row
  | .inl (.inr (.inl r)) => .B r.1
  | .inl (.inr (.inr t)) => family t.1
  | .inr _ => .pad

def side : Kind → Cut
  | .inl _ => .B
  | .inr false => .D
  | .inr true => .E

/-- A test may use fewer supporters in any region. D and E may also use
more columns than the decisive tests. Only the separate caps matter. -/
def cap (s : ℕ) (j : Kind) : Zone → ℕ
  | none => 29*s
  | some none => special s (side j)
  | some (some i) =>
    match j with
    | .inl k => if i = k then 30*s-10 else 0
    | .inr _ => 9*s

def fans (t : Test s) (g : Zone) : Finset (Voter s) :=
  if (t.2 g).card ≤ cap s t.1 g then t.2 g else ∅

def early (t : Test s) (v : Voter s) := v ∈ fans t (zone v)

def rows (s : ℕ) : Finset (Name s) := univ.image rowName
def nexts (s : ℕ) : Finset (Name s) := univ.image nextName

theorem row_card (s : ℕ) : Fintype.card (Row s) = seats s := by
  simp [Row, Column, seats, Fintype.card_prod]
  omega

theorem spot_card (s : ℕ) : Fintype.card (Spot s) = quota s := by
  simp [Spot, Column, quota, Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  omega

theorem voter_card (s : ℕ) : Fintype.card (Voter s) = seats s * quota s := by
  rw [Fintype.card_prod, row_card, spot_card]

theorem rotate_twice (v : Voter s) : rotate (rotate v) = v := by
  rcases v with ⟨⟨i,b⟩,_| (⟨j,x⟩|z)⟩ <;> rfl

theorem ordinary_dest (v : Voter s) (i : Column) (h : zone v = some (some i)) :
    (dest v).1 = i := by
  rcases v with ⟨⟨j,b⟩,_| (⟨k,x⟩|z)⟩ <;> simp [zone, place] at h
  exact h

theorem rows_card (s : ℕ) : (rows s).card = seats s := by
  have hin : Function.Injective (rowName (s := s)) :=
    fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  rw [rows, card_image_of_injective _ hin, card_univ, row_card]

theorem nexts_card (s : ℕ) : (nexts s).card = seats s := by
  have hin : Function.Injective (nextName (s := s)) :=
    fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))
  rw [nexts, card_image_of_injective _ hin, card_univ, row_card]

theorem limit_le (s : ℕ) (r : Cut) : limit s r ≤ finish s := by
  cases r <;> simp only [limit, stage, finish] <;> omega

theorem limit_two (s : ℕ) (r : Cut) : 2 ≤ limit s r := by
  unfold limit
  omega

theorem fans_card (t : Test s) (g : Zone) : (fans t g).card ≤ cap s t.1 g := by
  unfold fans
  split
  · assumption
  · simp

end RankElection
