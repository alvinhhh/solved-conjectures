import SharedCover
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Fin

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OrderCover
open Finset

abbrev A (d : ℕ) := Fin d
def M (d : ℕ) := d.choose (d / 2)
def L (d : ℕ) := d * M (d - 1)

def OrderOK {d : ℕ} (v : List (A d)) : Prop := v.Nodup ∧ v.toFinset = Finset.univ

def Valid {d : ℕ} (e : Edge (A d)) : Prop :=
  OrderOK e.1 ∧ move e.1 e.2 ≠ e.1

def Complete {d : ℕ} (E : Finset (Edge (A d))) : Prop :=
  (∀ e ∈ E, Valid e) ∧ ∀ S : Finset (A d), ∀ x ∉ S, serves E S x

def SimpleServes {d : ℕ} (E : Finset (Edge (A d))) (S : Finset (A d)) (x : A d) :=
  ∃ v w : List (A d), w.Nodup ∧ w.toFinset = S ∧
    trace v (w ++ [x]) ⊆ E ∧ (List.scanl move v (w ++ [x])).Nodup

def seedOrder {α : Type*} (p t : List α) : List α :=
  match p with
  | a :: b :: rest => b :: a :: (rest ++ t)
  | _ => p ++ t

def cleanEdges {d : ℕ} (E : Finset (Edge (A d))) : Finset (Edge (A d)) := by
  classical
  exact E.filter Valid

def cost2 (d r : ℕ) :=
  2 * (d-r) * M (d-r) + 2^r * ((d-r-1 + 2*r) * M (d-r) + 2^(d-r))

end OrderCover
