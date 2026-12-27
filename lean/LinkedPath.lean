import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! Paths with a specified vertex set and endpoints. -/
namespace LinkedStar
open Finset
variable {α : Type*} [DecidableEq α]

/-- A nonempty simple path, recording both endpoints and exactly the vertices traversed. -/
inductive Path (E : α → α → Prop) : α → Finset α → α → Prop where
  | point (a : α) : Path E a {a} a
  | next {a b c : α} {P : Finset α} (w : Path E a P b) (fresh : c ∉ P)
      (edge : E b c) : Path E a (insert c P) c

namespace Path
variable {E : α → α → Prop} {a b c d : α} {P Q : Finset α}

theorem start (w : Path E a P b) : a ∈ P := by
  induction w with
  | point => exact mem_singleton_self _
  | next _ _ _ ih => exact mem_insert_of_mem ih

theorem finish (w : Path E a P b) : b ∈ P := by
  cases w with
  | point => exact mem_singleton_self _
  | next => exact mem_insert_self _ _

theorem join (w : Path E a P b) (v : Path E c Q d)
    (h : Disjoint P Q) (e : E b c) : Path E a (P ∪ Q) d := by
  induction v with
  | point =>
    rw [union_singleton]
    exact w.next (disjoint_singleton_right.mp h) e
  | @next y z S _ hnew hyz ih =>
    have hp := disjoint_insert_right.mp h
    rw [union_insert]
    exact (ih hp.2).next (by simp [hp.1,hnew]) hyz

theorem rev (w : Path E a P b) (hs : ∀ x y, E x y → E y x) :
    Path E b P a := by
  induction w with
  | point => exact .point a
  | @next x y S _ hn hxy ih =>
    rw [← singleton_union]
    exact (Path.point y).join ih (disjoint_singleton_left.mpr hn) (hs _ _ hxy)

/-- Each step into K has a predecessor in F. The initial vertex is allowed to be in K. -/
theorem count_pred (w : Path E a P b) (K F : Finset α)
    (step : ∀ (A B : Finset α) (u v : α),
      Path E a A u → Path E v B b → Disjoint A B → P = A ∪ B →
      E u v → v ∈ K → u ∈ F) :
    (P ∩ K).card ≤ ((P.erase b) ∩ F).card + 1 := by
  induction w with
  | point =>
    have := card_le_card (show ({a} : Finset α) ∩ K ⊆ {a} from inter_subset_left)
    rw [card_singleton] at this
    omega
  | @next y z S w hn hyz ih =>
    have ind := ih (by
      intro A B i j p q hd he hij hj
      have hna : z ∉ A := fun hz => hn (by rw [he]; exact mem_union_left B hz)
      have hnb : z ∉ B := fun hz => hn (by rw [he]; exact mem_union_right A hz)
      apply step A (insert z B) i j p (q.next hnb hyz)
      · exact disjoint_insert_right.mpr ⟨hna,hd⟩
      · rw [he, union_insert]
      · exact hij
      · exact hj)
    rw [erase_insert hn]
    by_cases hz : z ∈ K
    · have hy := step S {z} y z w (.point z) (disjoint_singleton_right.mpr hn)
        (by rw [union_singleton]) hyz hz
      have hdrop := card_erase_of_mem (show y ∈ S ∩ F from mem_inter.mpr ⟨w.finish,hy⟩)
      have hp := card_pos.mpr (show (S ∩ F).Nonempty from ⟨y,mem_inter.mpr ⟨w.finish,hy⟩⟩)
      have hm : S.erase y ∩ F = (S ∩ F).erase y := by ext; simp
      rw [hm] at ind
      have H := card_le_card (show (insert z S ∩ K) ⊆ insert z (S ∩ K) by
        intro x hx
        rcases mem_inter.mp hx with ⟨hx,hk⟩
        rcases mem_insert.mp hx with rfl|h
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (mem_inter.mpr ⟨h,hk⟩))
      have := card_insert_le z (S ∩ K)
      omega
    · have H : insert z S ∩ K = S ∩ K := by
        ext x
        by_cases h : x = z
        · subst x; simp [hz]
        simp [h]
      rw [H]
      exact ind.trans (Nat.add_le_add_right
        (card_le_card (inter_subset_inter (erase_subset _ _) (Subset.refl _))) _)

end Path
#print axioms Path.count_pred
end LinkedStar
