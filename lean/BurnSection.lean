import BurnBase
import Mathlib.Data.Set.Card

/-! No section on a closed subsystem with more than three points. -/
namespace TripleBurn

private theorem col_same : ∀ i a : F, i + i + a = 1 → a = i + 1 := by decide

private theorem col_next : ∀ i a : F, i + (i + 1) + a = 1 → a = i := by decide

private theorem col_ne : ∀ i : F, i + 1 ≠ i := by decide

private theorem col_cases : ∀ a : F, a = 0 ∨ a = 1 ∨ a = 2 := by decide

/-- The points of `U` of colour `i`. -/
private def cls {X : Type} (U : Set X) (f : X → F) (i : F) : Set X :=
  {x | x ∈ U ∧ f x = i}

private theorem mem_cls {X : Type} {U : Set X} {f : X → F} {i : F} {x : X} :
    x ∈ cls U f i ↔ x ∈ U ∧ f x = i := Iff.rfl

/-- A point `p` of colour `i` maps the colour `i + 1` class bijectively onto the
other points of colour `i`. -/
private theorem cls_step {X : Type} [Fintype X] {s : Op X} (hs : Steiner s) {U : Set X}
    (hc : Closed s U) {f : X → F} (hf : SectionSum s U f) (i j : F) (hij : j = i + 1) :
    (cls U f i).ncard = 0 ∨ (cls U f j).ncard + 1 = (cls U f i).ncard := by
  subst hij
  rcases Set.eq_empty_or_nonempty (cls U f i) with h | ⟨p, hp⟩
  · left
    rw [h, Set.ncard_empty]
  · right
    obtain ⟨hpU, hfp⟩ := mem_cls.1 hp
    have hinj : Function.Injective (s p) := by
      intro a b hab
      calc a = s p (s p a) := (hs.cancel p a).symm
        _ = s p (s p b) := congrArg (s p) hab
        _ = b := hs.cancel p b
    have hpn : p ∉ s p '' cls U f (i + 1) := by
      rintro ⟨y, hy, hyp⟩
      obtain ⟨_, hfy⟩ := mem_cls.1 hy
      have hyp' : y = p := by
        calc y = s p (s p y) := (hs.cancel p y).symm
          _ = s p p := congrArg (s p) hyp
          _ = p := hs.idem p
      exact col_ne i (hfy.symm.trans ((congrArg f hyp').trans hfp))
    have hset : cls U f i = insert p (s p '' cls U f (i + 1)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU, hfx⟩ := mem_cls.1 hx
        by_cases hxp : x = p
        · exact Set.mem_insert_iff.2 (Or.inl hxp)
        · have h1 := hf p hpU x hxU (fun h => hxp h.symm)
          rw [hfp, hfx] at h1
          exact Set.mem_insert_iff.2
            (Or.inr ⟨s p x, mem_cls.2 ⟨hc p hpU x hxU, col_same i _ h1⟩, hs.cancel p x⟩)
      · intro hx
        rcases Set.mem_insert_iff.1 hx with hxp | ⟨y, hy, hyx⟩
        · rw [hxp]
          exact hp
        · obtain ⟨hyU, hfy⟩ := mem_cls.1 hy
          have hpy : p ≠ y := fun h =>
            col_ne i (hfy.symm.trans ((congrArg f h.symm).trans hfp))
          have h1 := hf p hpU y hyU hpy
          rw [hfp, hfy] at h1
          rw [← hyx]
          exact mem_cls.2 ⟨hc p hpU y hyU, col_next i _ h1⟩
    have h1 : (insert p (s p '' cls U f (i + 1))).ncard =
        (s p '' cls U f (i + 1)).ncard + 1 :=
      Set.ncard_insert_of_notMem hpn (Set.toFinite _)
    have h2 : (s p '' cls U f (i + 1)).ncard = (cls U f (i + 1)).ncard :=
      Set.ncard_image_of_injective _ hinj
    have h3 : (cls U f i).ncard = (insert p (s p '' cls U f (i + 1))).ncard :=
      congrArg Set.ncard hset
    omega

theorem no_section {X : Type} [Fintype X] {s : Op X} (hs : Steiner s) {U : Set X}
    (hc : Closed s U) (hn : 3 < U.ncard) (f : X → F) : ¬ SectionSum s U f := by
  intro hf
  have h0 := cls_step hs hc hf 0 1 (by decide)
  have h1 := cls_step hs hc hf 1 2 (by decide)
  have h2 := cls_step hs hc hf 2 0 (by decide)
  have hsub : U ⊆ cls U f 0 ∪ cls U f 1 ∪ cls U f 2 := by
    intro x hx
    rcases col_cases (f x) with h | h | h
    · exact Or.inl (Or.inl (mem_cls.2 ⟨hx, h⟩))
    · exact Or.inl (Or.inr (mem_cls.2 ⟨hx, h⟩))
    · exact Or.inr (mem_cls.2 ⟨hx, h⟩)
  have hle1 : U.ncard ≤ (cls U f 0 ∪ cls U f 1 ∪ cls U f 2).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : (cls U f 0 ∪ cls U f 1 ∪ cls U f 2).ncard ≤
      (cls U f 0 ∪ cls U f 1).ncard + (cls U f 2).ncard :=
    Set.ncard_union_le _ _
  have hle3 : (cls U f 0 ∪ cls U f 1).ncard ≤ (cls U f 0).ncard + (cls U f 1).ncard :=
    Set.ncard_union_le _ _
  omega

end TripleBurn

#print axioms TripleBurn.no_section
