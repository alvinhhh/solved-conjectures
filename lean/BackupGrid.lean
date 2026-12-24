import BackupFrame
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-! A finite grid with an extra bit for every branch label and slot.
Each line is specified by its colour and a point with that coordinate
erased. Unused labels do not affect incidence. -/
namespace Backup.Grid
open Finset
open scoped Classical

abbrev Label (k : ℕ) := Fin k × Fin (4*k)
abbrev Tag (k : ℕ) := Label k → Bool

structure Point (k : ℕ) where
  side : Bool
  tag : Tag k
  vec : Fin k → Fin (2*k)

noncomputable section
deriving instance Fintype for Point
end

abbrev Line (k : ℕ) := Point k × Fin k

variable {k : ℕ}

def toggle (t : Tag k) (a x : Label k) : Bool := if x = a then !(t x) else t x

theorem twice (t : Tag k) (a : Label k) : toggle (toggle t a) a = t := by
  funext i
  by_cases h : i = a <;> simp [toggle,h]

theorem toggles (t : Tag k) : Function.Injective (toggle t) := by
  intro a b h
  by_contra ne
  have e := congrFun h a
  simp [toggle,ne] at e

def jump (v : Point k) (i : Fin k) (s : Fin (4*k)) : Point k :=
  ⟨!v.side, toggle v.tag (i,s), v.vec⟩

def straight (v : Point k) (i : Fin k) (w : Point k) : Prop :=
  ∃ s, jump v i s = w

theorem undo (v : Point k) (i : Fin k) (s : Fin (4*k)) :
    jump (jump v i s) i s = v := by
  simp [jump,twice]

theorem rev {v w : Point k} {i : Fin k} (h : straight v i w) : straight w i v := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨s,undo _ _ _⟩

def mask (v : Point k) (i : Fin k) : Point k :=
  { v with vec := fun j => if j = i then ⟨0,by have := i.isLt; omega⟩ else v.vec j }

def layout (k : ℕ) : Board k (Point k) (Line k) where
  line v i := (mask v i, i)
  sign a := a.1.side
  color a := a.2
  parallel _ _ _ := rfl
  hue _ _ := rfl
  branch := straight
  reverse := rev
  cross a b := a.2 = b.2 ∧ straight a.1 a.2 b.1
  flip := by
    rintro ⟨u,i⟩ ⟨v,j⟩ ⟨e,h⟩
    change i = j at e
    subst j
    exact ⟨rfl,rev h⟩
  opposite := by
    rintro a b ⟨_,s,eq⟩
    rw [← eq]
    simp [jump]
  aligned := fun h => h.1
  direct := by
    rintro v i w ⟨s,rfl⟩
    exact ⟨rfl,s,rfl⟩
  indirect := by
    rintro v i w ⟨s,rfl⟩ j ne ⟨_,t,e⟩
    have he : toggle v.tag (j,t) = toggle v.tag (i,s) := congrArg Point.tag e
    exact ne (congrArg Prod.fst (toggles _ he))

noncomputable def dest (v : Point k) (i : Fin k) : Finset (Point k) :=
  univ.image (jump v i)

theorem dest_size (v : Point k) (i : Fin k) : (dest v i).card = 4*k := by
  have h : Function.Injective (jump v i) := by
    intro s t e
    have a : toggle v.tag (i,s) = toggle v.tag (i,t) := congrArg Point.tag e
    exact congrArg Prod.snd (toggles _ a)
  rw [dest,card_image_of_injective _ h,card_univ,Fintype.card_fin]

theorem dest_mem {v w : Point k} {i : Fin k} :
    w ∈ dest v i ↔ straight v i w := by simp [dest,straight]

end Backup.Grid

#print axioms Backup.Grid.Label
#print axioms Backup.Grid.Tag
#print axioms Backup.Grid.Point
#print axioms Backup.Grid.Line
#print axioms Backup.Grid.toggle
#print axioms Backup.Grid.twice
#print axioms Backup.Grid.toggles
#print axioms Backup.Grid.jump
#print axioms Backup.Grid.straight
#print axioms Backup.Grid.undo
#print axioms Backup.Grid.rev
#print axioms Backup.Grid.mask
#print axioms Backup.Grid.layout
#print axioms Backup.Grid.dest
#print axioms Backup.Grid.dest_size
#print axioms Backup.Grid.dest_mem
