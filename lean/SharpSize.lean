import SharpFamilies
import Mathlib.GroupTheory.Index

/-! The complementary factor has the prescribed size in every quotient. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {H K L : AddSubgroup G} {A B D : Set G}

def red (H : AddSubgroup G) : G →+ G ⧸ H := QuotientAddGroup.mk' H

def labels (H : AddSubgroup G) (A : Set G) : Set (G ⧸ H) := red H '' A

theorem red_surj (H : AddSubgroup G) : Function.Surjective (red H) :=
  QuotientAddGroup.mk'_surjective H

theorem red_zero {x : G} : red H x = 0 ↔ x ∈ H := QuotientAddGroup.eq_zero_iff x

theorem red_eq {x y : G} : red H x = red H y ↔ x - y ∈ H := by
  rw [← sub_eq_zero, ← map_sub, red_zero]

theorem red_mono (hk : H ≤ K) {x y : G} (h : red H x = red H y) :
    red K x = red K y :=
  red_eq.mpr (hk (red_eq.mp h))

theorem label {x : G} (H : AddSubgroup G) (h : x ∈ A) : red H x ∈ labels H A :=
  ⟨x,h,rfl⟩

theorem mem_spread_iff {x : G} : x ∈ spread H A ↔ red H x ∈ labels H A := by
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,ha,(red_eq.mpr he).symm⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨a,ha,red_eq.mp he.symm⟩

theorem stable_label (s : H ≤ per A) {x : G} : red H x ∈ labels H A ↔ x ∈ A :=
  ⟨fun h => spread_le s (mem_spread_iff.mpr h), label H⟩

def combine (H : AddSubgroup G) (A B : Set G) (z : labels H A × labels H B) :
    G ⧸ H := z.1.val + z.2.val

theorem Cover.bijective (h : Cover H A B) : Function.Bijective (combine H A B) := by
  constructor
  · rintro ⟨⟨_,a,ha,rfl⟩,⟨_,b,hb,rfl⟩⟩ ⟨⟨_,c,hc,rfl⟩,⟨_,d,hd,rfl⟩⟩ e
    change red H a + red H b = red H c + red H d at e
    have h₁ : a + b - a ∈ B := by rwa [add_sub_cancel_left]
    have h₂ : a + b - c ∈ B := by
      apply (stable_label h.stable).mp
      rw [map_sub,map_add,e,add_sub_cancel_left]
      exact label H hd
    have he := red_eq.mpr (h.unique (a+b) a ha c hc h₁ h₂)
    rw [he] at e
    exact Prod.ext (Subtype.ext he) (Subtype.ext (add_left_cancel e))
  · intro y
    obtain ⟨x,rfl⟩ := red_surj H y
    obtain ⟨a,ha,hb⟩ := h.covers x
    refine ⟨(⟨red H a,label H ha⟩,⟨red H (x-a),label H hb⟩),?_⟩
    change red H a + red H (x-a) = red H x
    rw [← map_add,show a + (x-a) = x by abel]

noncomputable def size (H : AddSubgroup G) (A : Set G) :=
  Nat.card (G ⧸ H) / Nat.card (labels H A)

theorem Cover.size [Finite G] (h : Cover H A B) :
    Nat.card (labels H B) = SharpSeries.size H A := by
  obtain ⟨a,ha,_⟩ := h.covers 0
  have hn : Nonempty (labels H A) := ⟨⟨_,label H ha⟩⟩
  have e := Nat.card_eq_of_bijective _ h.bijective
  rw [Nat.card_prod] at e
  rw [SharpSeries.size, ← e, Nat.mul_div_cancel_left _ Nat.card_pos]


end SharpSeries
