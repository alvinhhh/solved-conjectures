import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

variable {V : Type*}

abbrev Family (V : Type*) := Finset (Finset V)

/-- A largest coface, equivalently a unique maximal coface in a finite family. -/
structure Free (K : Family V) (s t : Finset V) : Prop where
  face : s ∈ K
  top : t ∈ K
  sub : s ⊆ t
  greatest : ∀ u ∈ K, s ⊆ u → u ⊆ t

def MaximalFace (K : Family V) (u : Finset V) : Prop :=
  u ∈ K ∧ ∀ w ∈ K, u ⊆ w → w = u

def removeStar (K : Family V) (s : Finset V) : Family V :=
  K.filter fun u ↦ ¬s ⊆ u

/-- Reduction to the void family, charging the cardinality of each free face. -/
inductive Collapses (d : ℕ) : Family V → Prop
  | empty : Collapses d ∅
  | step {K : Family V} {s t : Finset V} (size : #s ≤ d) (free : Free K s t)
      (next : Collapses d (removeStar K s)) : Collapses d K

variable {K : Family V} {s t u : Finset V} {d : ℕ}

theorem mem_removeStar : u ∈ removeStar K s ↔ u ∈ K ∧ ¬s ⊆ u := mem_filter

theorem Free.interval (f : Free K s t) :
    u ∈ removeStar K s ↔ u ∈ K ∧ ¬(s ⊆ u ∧ u ⊆ t) := by
  rw [mem_removeStar]
  exact ⟨fun h ↦ ⟨h.1,fun x ↦ h.2 x.1⟩,
    fun h ↦ ⟨h.1,fun x ↦ h.2 ⟨x,f.greatest _ h.1 x⟩⟩⟩

theorem hasMax (hs : s ∈ K) : ∃ t, MaximalFace K t ∧ s ⊆ t := by
  let B := K.filter fun x ↦ s ⊆ x
  have h : B.Nonempty := ⟨s,mem_filter.mpr ⟨hs,Subset.rfl⟩⟩
  obtain ⟨t,ht,largest⟩ := exists_max_image B Finset.card h
  obtain ⟨tk,st⟩ := mem_filter.mp ht
  refine ⟨t,⟨tk,?_⟩,st⟩
  intro w wk tw
  exact (eq_of_subset_of_card_le tw (largest w (mem_filter.mpr ⟨wk,st.trans tw⟩))).symm

theorem free_iff :
    Free K s t ↔ s ∈ K ∧ MaximalFace K t ∧ s ⊆ t ∧
      ∀ w, MaximalFace K w → s ⊆ w → w = t := by
  constructor
  · intro f
    refine ⟨f.face,⟨f.top,?_⟩,f.sub,?_⟩
    · intro w wk tw
      exact Subset.antisymm (f.greatest _ wk (f.sub.trans tw)) tw
    · intro w hw sw
      exact (hw.2 _ f.top (f.greatest _ hw.1 sw)).symm
  · rintro ⟨hs,ht,st,unique⟩
    refine ⟨hs,ht.1,st,?_⟩
    intro w wk sw
    obtain ⟨v,hv,wv⟩ := hasMax wk
    exact (unique v hv (sw.trans wv)) ▸ wv

theorem Collapses.mono (h : Collapses d K) {e : ℕ} (de : d ≤ e) : Collapses e K := by
  induction h with
  | empty => exact .empty
  | step h f _ ih => exact .step (h.trans de) f ih

theorem collapses_of_size (bound : ∀ u ∈ K, #u ≤ d) : Collapses d K := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    rcases eq_empty_or_nonempty K with rfl|⟨u,hu⟩
    · exact .empty
    obtain ⟨t,ht,_⟩ := hasMax hu
    have f : Free K t t := by
      refine ⟨ht.1,ht.1,Subset.rfl,?_⟩
      intro w wk tw
      exact (ht.2 w wk tw).subset
    apply Collapses.step (bound _ ht.1) f
    have ss : removeStar K t ⊂ K :=
      ⟨filter_subset _ _,fun h ↦ (mem_removeStar.mp (h ht.1)).2 Subset.rfl⟩
    exact ih _ ss (fun w hw ↦ bound w (mem_removeStar.mp hw).1)

def DownClosed (K : Family V) : Prop := ∀ s ∈ K, ∀ u ⊆ s, u ∈ K

theorem DownClosed.remove (h : DownClosed K) (s : Finset V) :
    DownClosed (removeStar K s) := by
  intro a ha b sub
  obtain ⟨ak,n⟩ := mem_removeStar.mp ha
  exact mem_removeStar.mpr ⟨h _ ak _ sub,fun e ↦ n (e.trans sub)⟩

end ClawStars
end
