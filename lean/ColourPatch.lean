import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
Patching bounded recolourings of ordered independent sets.
A list X gives a set of base vertices X i for each colour i.
-/

namespace ColourPatch

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def covers (s : Finset C) (X : C → Finset V) : Prop :=
  ∀ v : V, ∃ i ∈ s, v ∈ X i

def outside (s : Finset C) (X Y : C → Finset V) : Prop :=
  ∀ i ∉ s, X i = Y i

def count (s : Finset C) (X : C → Finset V) (v : V) : ℕ :=
  ∑ i ∈ s, if v ∈ X i then 1 else 0

def balanced (s : Finset C) (X Y : C → Finset V) : Prop :=
  ∀ v, count s X v = count s Y v

variable {b s : Finset C} {X Y : C → Finset V}

theorem split_count (h : b ⊆ s) (Z : C → Finset V) (v : V) :
    count (s \ b) Z v + count b Z v = count s Z v :=
  Finset.sum_sdiff h

theorem enlarge (hs : b ⊆ s) (hb : balanced b X Y) (ho : outside b X Y) :
    balanced s X Y := by
  intro v
  have h : count (s \ b) X v = count (s \ b) Y v := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ho i (Finset.mem_sdiff.mp hi).2]
  rw [← split_count hs X, ← split_count hs Y, hb v, h]

omit [DecidableEq C] in
theorem keep_cover (hb : balanced s X Y) (hc : covers s X) : covers s Y := by
  intro v
  obtain ⟨i, hi, hv⟩ := hc v
  have h1 : 1 ≤ count s X v := by
    unfold count
    have hl := Finset.single_le_sum (f := fun j => if v ∈ X j then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) hi
    simpa only [ite_eq_left hv] using hl
  rw [hb v] at h1
  by_contra h
  have hz : count s Y v = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right fun he => h ⟨j, hj, he⟩
  omega

def replaceBlock (b : Finset C) (X Y : C → Finset V) (i : C) : Finset V :=
  if i ∈ b then Y i else X i

theorem replace_balanced (hb : balanced b X Y) :
    balanced b X (replaceBlock b X Y) := by
  intro v
  rw [hb v]
  apply Finset.sum_congr rfl
  intro i hi
  simp [replaceBlock, hi]

theorem remainder (hs : b ⊆ s) (h : balanced s X Y) (hb : balanced b X Y) :
    balanced (s \ b) (replaceBlock b X Y) Y := by
  intro v
  have h1 := split_count hs X v
  rw [hb v, h v] at h1
  have h2 := split_count hs Y v
  have hr : count (s \ b) X v = count (s \ b) Y v := by omega
  rw [← hr]
  apply Finset.sum_congr rfl
  intro i hi
  simp [replaceBlock, (Finset.mem_sdiff.mp hi).2]

variable [Fintype V] [Fintype C]

/-- The small zero-sum sublist property, with one specified index. -/
def smallBlocks (V C : Type) [DecidableEq V] (d : ℕ) : Prop :=
  ∀ (X Y : C → Finset V) (s : Finset C) (i : C), i ∈ s → balanced s X Y →
    ∃ b ⊆ s, i ∈ b ∧ b.card ≤ d ∧ balanced b X Y

/-- Borrow one occurrence per vertex, and an additional slot for the spare. -/
theorem augment {d : ℕ} (bc : b.card ≤ d) (hb : balanced b X Y) (ho : outside b X Y)
    (hc : covers Finset.univ X) (sp : C) (he : Y sp = ∅) :
    ∃ t : Finset C, t.card ≤ d + Fintype.card V + 1 ∧
      outside t X Y ∧ balanced t X Y ∧ covers t X ∧ ∃ i ∈ t, Y i = ∅ := by
  choose f hf using (fun v : V => show ∃ i, v ∈ X i from
    (hc v).imp fun _ h => h.2)
  let u := Finset.univ.image f
  let t := insert sp (b ∪ u)
  have hbt : b ⊆ t := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
  have ht : t.card ≤ d + Fintype.card V + 1 := by
    have hu : u.card ≤ Fintype.card V := Finset.card_image_le
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_union_le b u).trans (Nat.add_le_add bc hu)))
  refine ⟨t, ht, fun i hi => ho i (fun h => hi (hbt h)), enlarge hbt hb ho, ?_,
    sp, Finset.mem_insert_self _ _, he⟩
  intro v
  exact ⟨f v, Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem f (Finset.mem_univ v))), hf v⟩

end ColourPatch

#print axioms ColourPatch.covers
#print axioms ColourPatch.outside
#print axioms ColourPatch.count
#print axioms ColourPatch.balanced
#print axioms ColourPatch.split_count
#print axioms ColourPatch.enlarge
#print axioms ColourPatch.keep_cover
#print axioms ColourPatch.replaceBlock
#print axioms ColourPatch.replace_balanced
#print axioms ColourPatch.remainder
#print axioms ColourPatch.smallBlocks
#print axioms ColourPatch.augment
