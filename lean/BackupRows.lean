import BackupGrid
import Mathlib.Tactic.Ring

namespace Backup.Grid
open Finset
open scoped Classical

variable {k : ℕ}

theorem enough (hk : 2 ≤ k) : 4*k*k ≤ Fintype.card (Point k) := by
  let t : Tag k := fun _ => false
  let f : Label k → Point k := fun a =>
    ⟨false,toggle t a,fun _ => ⟨0, by omega⟩⟩
  have inj : Function.Injective f :=
    fun _ _ h => toggles t (congrArg Point.tag h)
  have a := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at a
  exact (show 4*k*k = k*(4*k) by ring).le.trans a

theorem mask_equal (u v : Point k) (i : Fin k) :
    mask u i = mask v i ↔ u.side = v.side ∧ u.tag = v.tag ∧ ∀ j, j ≠ i → u.vec j = v.vec j := by
  constructor
  · intro eq
    have hside := congrArg Point.side eq
    have htag := congrArg Point.tag eq
    refine ⟨hside,htag,?_⟩
    intro j hj
    have a := congrFun (congrArg Point.vec eq) j
    simpa [mask,hj] using a
  · rintro ⟨hs,ht,h⟩
    unfold mask
    rw [Point.mk.injEq]
    refine ⟨hs,ht,?_⟩
    · funext j
      by_cases e : j = i
      · simp [e]
      · simp [e,h j e]

theorem row (v : Point k) (i : Fin k) :
    ∃ F : Finset (Point k), F.card = 2*k ∧
      ∀ w, w ∈ F ↔ (layout k).line w i = (layout k).line v i := by
  let f := fun a : Fin (2*k) => { v with vec := fun j => if j = i then a else v.vec j }
  have inj : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun (congrArg Point.vec h) i
  refine ⟨univ.image f, by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin], ?_⟩
  intro w
  have line : (layout k).line w i = (layout k).line v i ↔ mask w i = mask v i := by
    simp only [layout, Prod.mk.injEq, and_true]
  rw [line,mask_equal,mem_image]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact ⟨rfl,rfl,fun j hj => by simp [f,hj]⟩
  · rintro ⟨hs,ht,h⟩
    refine ⟨w.vec i,mem_univ _,?_⟩
    cases w
    simp only [f,Point.mk.injEq]
    refine ⟨hs.symm,ht.symm,?_⟩
    funext j
    by_cases e : j = i
    · simp [e]
    · simpa [e] using (h j e).symm

theorem unique (v u : Point k) (i j : Fin k) (ne : i ≠ j)
    (a : (layout k).line v i = (layout k).line u i)
    (b : (layout k).line v j = (layout k).line u j) :
    v = u := by
  have h := (mask_equal v u i).mp (congrArg Prod.fst a)
  have l := (mask_equal v u j).mp (congrArg Prod.fst b)
  have eq : v.vec = u.vec := by
    funext m
    by_cases e : m = i
    · subst m
      exact l.2.2 i ne
    · exact h.2.2 m e
  cases v
  cases u
  rw [Point.mk.injEq]
  exact ⟨h.1,h.2.1,eq⟩

theorem sparse (v : Point k) (i : Fin k) (a : Line k)
    (w : Point k) (hw : w ∈ dest v i) (u : Point k) (hu : u ∈ dest v i)
    (hw' : (layout k).Beside a w) (hu' : (layout k).Beside a u) : w = u := by
  obtain ⟨s,rfl⟩ := dest_mem.mp hw
  obtain ⟨t,rfl⟩ := dest_mem.mp hu
  obtain ⟨j,rfl⟩ := hw'
  obtain ⟨m,e⟩ := hu'
  have he : toggle v.tag (i,s) = toggle v.tag (i,t) := congrArg (fun x : Line k => x.1.tag) e
  exact congrArg (jump v i) (congrArg Prod.snd (toggles _ he))

end Backup.Grid

#print axioms Backup.Grid.enough
#print axioms Backup.Grid.mask_equal
#print axioms Backup.Grid.row
#print axioms Backup.Grid.unique
#print axioms Backup.Grid.sparse
