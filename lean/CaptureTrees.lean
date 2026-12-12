import CaptureExistence
import CaptureProjection
import FreshPolicies

/-! A forcing tree can only stop at an actual block. At each internal node
at least one response exists and every response has a losing continuation.
Choices at distinct nodes, even with identical populations, can differ. -/
noncomputable section
open Finset

namespace CaptureEvents

inductive Force {U I X : Type} (arrive : U → I → Prop) (update : U → I → U)
    (play : U → Finset X → I → Finset X → Prop) (bad : U → Finset X → Prop) :
    U → Finset X → Prop where
  | stop {V C} (fail : bad V C) : Force arrive update play bad V C
  | step {V C v} (ok : arrive V v) (live : ∃ D, play (update V v) C v D)
      (rest : ∀ D, play (update V v) C v D → Force arrive update play bad (update V v) D) :
      Force arrive update play bad V C

end CaptureEvents

namespace ThreeCenters.Fresh
variable {m e N : ℕ} {C D : Panel} {A : ℝ} {V : Crowd} {v : Person}

theorem available (h : panel m e C) (hv : v ∈ V) :
    ∃ D, respond m e V C v D := by
  by_cases hy : ∃ y, fresh m e C V v y
  · obtain ⟨y,prop⟩ := hy
    have hn : y ∉ C := fun hm => (lt_irrefl _) (prop.2.1 y hm)
    have size : (insert y C).card = e+3+1 := by rw [card_insert_of_notMem hn,h.1]
    obtain ⟨D,hd,hs,f⟩ := CaptureEvents.assignment_exists (cost m) size ⟨v,hv⟩
    exact ⟨D,.inr ⟨y,prop,hd,hs,.inl f⟩⟩
  exact ⟨C,.inl ⟨fun y p => hy ⟨y,p⟩,rfl⟩⟩

theorem preserves (h : panel m e C) (r : respond m e V C v D) : panel m e D := by
  rcases r with ⟨_,rfl⟩|⟨y,prop,hd,hs,_⟩
  · exact h
  refine ⟨hd,fun z hz => ?_⟩
  rcases mem_insert.mp (hs hz) with rfl|old
  · exact prop.1
  exact h.2 _ old

def forced (m e N : ℕ) (A : ℝ) :=
  CaptureEvents.Force (fun V v => legal m e N v ∧ v ∉ V) (fun V v => insert v V)
    (respond m e) (fun V C => blocked m e A C V)

theorem Defeat.force (d : Defeat m e N A V C) (hc : panel m e C) : forced m e N A V C := by
  induction d with
  | bad b => exact .stop b
  | add hp hn _ ih =>
    exact .step ⟨hp,hn⟩ (available hc (mem_insert_self _ _)) (fun D r => ih D r (preserves hc r))

end ThreeCenters.Fresh

namespace FiveCenters.Padded
variable {t m H : ℕ} {A : ℝ} {U : List (Person t)} {C D : Finset (Base t)}

def panel (m : ℕ) (C : Finset (Base t)) := C.card = 5+t ∧ ∀ y ∈ C, site m y

theorem start_panel (m t : ℕ) : panel m (embed t seeds.toFinset) := by
  refine ⟨?_,?_⟩
  · rw [embed_card]; congr 1
  rintro (y|i) hy
  · rw [embed_left,List.mem_toFinset] at hy
    change Site m y
    simp [seeds] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [Site]
  · exact True.intro

theorem preserves (hc : panel m C) (r : TargetPolicy m A U C D) : panel m D := by
  rcases r with rfl|⟨_,y,hy,hd,hs,_⟩
  · exact hc
  refine ⟨hd,fun z hz => ?_⟩
  rcases mem_insert.mp (hs hz) with rfl|old
  · exact hy
  exact hc.2 _ old

theorem available {y : Base t} (h : panel m C) (n : U ≠ []) (fail : ¬ FairK m A U C)
    (ok : site m y) (new : y ∉ C) :
    ∃ D, TargetPolicy m A U C D ∧
      CaptureEvents.choose (cost m) (5+t) U.toFinset (insert y C) D := by
  have size : (insert y C).card = 5+t+1 := by rw [card_insert_of_notMem new,h.1]
  have live : U.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U n
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨D,hd,hs,f⟩ := CaptureEvents.assignment_exists (cost m) size live
  exact ⟨D,.inr ⟨fail,y,ok,hd,hs,.inl f⟩,hd,hs,.inl f⟩

def forced (t m H : ℕ) (A : ℝ) :=
  CaptureEvents.Force (fun (V : List (Person t)) v => legal m H v ∧ v ∉ V)
    (fun V v => v :: V) (fun V C _ D => TargetPolicy m A V C D) (fun V C => ¬ FairK m A V C)

theorem force_target (d : DefeatK m H A (TargetPolicy m A) U C) (hc : panel m C) :
    forced t m H A U C := by
  induction d with
  | loss bad => exact .stop (fun fair => bad ⟨hc.1,hc.2,fair⟩)
  | insert v hp hn _ ih =>
    exact .step ⟨hp,hn⟩ ⟨_,.inl rfl⟩ (fun D r => ih D r (preserves hc r))

end FiveCenters.Padded

#print axioms CaptureEvents.Force
#print axioms ThreeCenters.Fresh.available
#print axioms ThreeCenters.Fresh.preserves
#print axioms ThreeCenters.Fresh.forced
#print axioms ThreeCenters.Fresh.Defeat.force
#print axioms FiveCenters.Padded.panel
#print axioms FiveCenters.Padded.start_panel
#print axioms FiveCenters.Padded.preserves
#print axioms FiveCenters.Padded.available
#print axioms FiveCenters.Padded.forced
#print axioms FiveCenters.Padded.force_target
