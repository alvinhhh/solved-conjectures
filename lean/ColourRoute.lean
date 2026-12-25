import ColourPatch
import ColourCovers
import Mathlib.Logic.Relation

/-!
A move transfers an occurrence between two positions of a list. The predicate
on entries may, for example, require that a set of vertices is independent.
-/

namespace ColourPatch

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def Step (ok : Finset V → Prop) (s : Finset C) (X Y : C → Finset V) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, ∃ v ∈ X i, i ≠ j ∧ v ∉ X j ∧
    ok ((X i).erase v) ∧ ok (insert v (X j)) ∧
    Y i = (X i).erase v ∧ Y j = insert v (X j) ∧
    ∀ l, l ≠ i → l ≠ j → Y l = X l

abbrev Route (ok : Finset V → Prop) (s : Finset C) :=
  Relation.ReflTransGen (Step ok s)

def restrictTo (s : Finset C) (X : C → Finset V) (i : C) : Finset V :=
  if i ∈ s then X i else ∅

variable {X Y Z : C → Finset V} {s : Finset C} {ok : Finset V → Prop}

omit [DecidableEq V] in
theorem restore (h : outside s X Y) : replaceBlock s X (restrictTo s Y) = Y := by
  funext i
  by_cases hi : i ∈ s
  · simp [replaceBlock, restrictTo, hi]
  · simpa only [replaceBlock, ite_eq_right hi] using h i hi

variable [Fintype C]

theorem lift_step (X : C → Finset V) (h : Step ok s Y Z) :
    Step ok Finset.univ (replaceBlock s X Y) (replaceBlock s X Z) := by
  obtain ⟨i, hi, j, hj, v, hv, hij, hn, ha, hb, he, hf, hg⟩ := h
  refine ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, v, ?_, hij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [replaceBlock, hi] using hv
  · simpa [replaceBlock, hj] using hn
  · simpa [replaceBlock, hi] using ha
  · simpa [replaceBlock, hj] using hb
  · simpa [replaceBlock, hi] using he
  · simpa [replaceBlock, hj] using hf
  · intro l hli hlj
    simp only [replaceBlock, hg l hli hlj]

theorem lift_route (X : C → Finset V) (h : Route ok s Y Z) :
    Route ok Finset.univ (replaceBlock s X Y) (replaceBlock s X Z) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (lift_step X step)

/-- Only moves within s are allowed. All other positions are blank. -/
def shortRoutes (ok : Finset V → Prop) (bound : ℕ) (C : Type) [DecidableEq C] : Prop :=
  ∀ (s : Finset C) (X Y : C → Finset V), s.card ≤ bound →
    (∀ i ∈ s, ok (X i)) → (∀ i ∈ s, ok (Y i)) → balanced s X Y → covers s X →
    (∃ i ∈ s, Y i = ∅) → Route ok s (restrictTo s X) (restrictTo s Y)

theorem use_short {d : ℕ} (hl : shortRoutes ok d C) (hs : s.card ≤ d)
    (hx : ∀ i, ok (X i)) (hy : ∀ i, ok (Y i)) (ho : outside s X Y)
    (hb : balanced s X Y) (hc : covers s X) (he : ∃ i ∈ s, Y i = ∅) :
    Route ok Finset.univ X Y := by
  have h := hl s X Y hs (fun i _ => hx i) (fun i _ => hy i) hb hc he
  have h' := lift_route X h
  have hxx : outside s X X := fun _ _ => rfl
  rw [restore hxx, restore ho] at h'
  exact h'

variable [Fintype V]

/-- Resolve at most m positions, always doing the block containing the
designated spare first if its position is still unresolved. -/
theorem patch_remaining {d : ℕ} (small : smallBlocks V C d)
    (hl : shortRoutes ok (d + Fintype.card V + 1) C)
    (hy : ∀ i, ok (Y i)) (sp : C) (he : Y sp = ∅)
    (m : ℕ) (hm : s.card ≤ m) (hx : ∀ i, ok (X i))
    (ho : outside s X Y) (hb : balanced s X Y) (hc : covers Finset.univ X) :
    Route ok Finset.univ X Y := by
  induction m generalizing X s with
  | zero =>
    have hs := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    have hxy : X = Y := funext fun i => ho i (by simp [hs])
    rw [hxy]
  | succ m ih =>
    by_cases hs : s = ∅
    · have hxy : X = Y := funext fun i => ho i (by simp [hs])
      rw [hxy]
    obtain ⟨i, hi, hsp⟩ : ∃ i ∈ s, sp ∈ s → i = sp := by
      by_cases hw : sp ∈ s
      · exact ⟨sp, hw, fun _ => rfl⟩
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      exact ⟨j, hj, fun h => (hw h).elim⟩
    obtain ⟨b, hbs, hib, hbc, hbal⟩ := small X Y s i hi hb
    let W := replaceBlock b X Y
    have hw : ∀ j, ok (W j) := by
      intro j
      by_cases hj : j ∈ b
      · simpa [W, replaceBlock, hj] using hy j
      · simpa [W, replaceBlock, hj] using hx j
    have hob : outside b X W := by
      intro j hj
      simp [W, replaceBlock, hj]
    have hbw : balanced b X W := replace_balanced hbal
    have hwe : W sp = ∅ := by
      by_cases hp : sp ∈ s
      · have hpb : sp ∈ b := hsp hp ▸ hib
        simp [W, replaceBlock, hpb, he]
      · rw [← hob sp (fun h => hp (hbs h)), ho sp hp, he]
    obtain ⟨t, ht, hout, hbt, hct, het⟩ := augment hbc hbw hob hc sp hwe
    have step := use_short hl ht hx hw hout hbt hct het
    have hrem : (s \ b).card ≤ m := by
      have hp := Finset.card_pos.mpr (show b.Nonempty from ⟨i, hib⟩)
      rw [Finset.card_sdiff_of_subset hbs]
      omega
    have hr : outside (s \ b) W Y := by
      intro j hj
      by_cases hjb : j ∈ b
      · simp [W, replaceBlock, hjb]
      · have hjs : j ∉ s := fun h => hj (Finset.mem_sdiff.mpr ⟨h, hjb⟩)
        rw [← hob j hjb, ho j hjs]
    exact step.trans (ih hrem hw hr (remainder hbs hb hbal)
      (keep_cover (enlarge (Finset.subset_univ b) hbw hob) hc))

/-- Bounded transfer paths suffice to reach any target with a spare
position for arbitrary positive vertex counts. -/
theorem global_route {d : ℕ} (small : smallBlocks V C d)
    (hl : shortRoutes ok (d + Fintype.card V + 1) C)
    (hx : ∀ i, ok (X i)) (hy : ∀ i, ok (Y i))
    (hb : balanced Finset.univ X Y) (hc : covers Finset.univ X)
    (he : ∃ i, Y i = ∅) : Route ok Finset.univ X Y := by
  obtain ⟨sp, hs⟩ := he
  exact patch_remaining small hl hy sp hs _ le_rfl hx
    (fun i h => (h (Finset.mem_univ i)).elim) hb hc

end ColourPatch

#print axioms ColourPatch.Step
#print axioms ColourPatch.Route
#print axioms ColourPatch.restrictTo
#print axioms ColourPatch.restore
#print axioms ColourPatch.lift_step
#print axioms ColourPatch.lift_route
#print axioms ColourPatch.shortRoutes
#print axioms ColourPatch.use_short
#print axioms ColourPatch.patch_remaining
#print axioms ColourPatch.global_route
