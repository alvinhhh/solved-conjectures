import InnerDefs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.BoundedOrder.Basic

/-!
# Regressive maps on pointed chains

The order test is optional. When used, comparison is only between points
whose images are above bottom. Partial maps use bottom for undefined.
-/

open InnerMatrix

namespace RegChain

variable {X : Type} [LinearOrder X] [OrderBot X] {b : Prop}

def Legal (b : Prop) (f : X → X) : Prop :=
  (∀ i, f i ≤ i) ∧ (b → ∀ ⦃i j⦄, i ≤ j → f j ≠ ⊥ → f i ≤ f j)

def maps (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] :
    Submonoid (Function.End X) where
  carrier := {f | Legal b f}
  one_mem' := ⟨fun _ => le_rfl, fun _ _ _ h _ => h⟩
  mul_mem' := by
    intro f g hf hg
    refine ⟨fun i => (hf.1 (g i)).trans (hg.1 i), ?_⟩
    intro hb i j hij hpos
    have hj : g j ≠ ⊥ := fun hz =>
      hpos (le_bot_iff.mp ((hf.1 (g j)).trans hz.le))
    exact hf.2 hb (hg.2 hb hij hj) hpos

abbrev M (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] := ↥(maps b X)

def atPt (a : M b X) (i : X) : X := a.val i

theorem ext {a c : M b X} (h : ∀ i, atPt a i = atPt c i) : a = c :=
  Subtype.ext (funext h)

theorem down (a : M b X) (i : X) : atPt a i ≤ i := a.property.1 i

@[simp] theorem at_bot (a : M b X) : atPt a ⊥ = ⊥ :=
  le_bot_iff.mp (down a _)

@[simp] theorem at_one (i : X) : atPt (1 : M b X) i = i := rfl

@[simp] theorem at_mul (a c : M b X) (i : X) :
    atPt (a*c) i = atPt a (atPt c i) := rfl

theorem mul_fix (a c : M b X) (i : X) :
    atPt (a*c) i = i ↔ atPt a i = i ∧ atPt c i = i := by
  rw [at_mul]
  constructor
  · intro h
    have he : atPt c i = i := le_antisymm (down c i) (h.ge.trans (down a _))
    exact ⟨by rwa [he] at h, he⟩
  · rintro ⟨ha,hc⟩
    rw [hc,ha]

/-- A point above z that can be diverted without changing any of the
prescribed roots. For partial monotone maps this means the same gap. -/
def Spare (b : Prop) (A : Set X) (z : X) : Prop :=
  ∃ y, z < y ∧ y ∉ A ∧ (b → ∀ r ∈ A, r ≤ y → r ≤ z)

omit [OrderBot X] in
theorem Spare.restrict {A C : Set X} {z : X} (h : Spare b A z) (hc : C ⊆ A) :
    Spare b C z := by
  obtain ⟨y,hzy,hy,hb⟩ := h
  exact ⟨y,hzy,fun h => hy (hc h),fun he r hr => hb he r (hc hr)⟩

def FixAll (A : Set X) (s : M b X) : Prop := ∀ i ∈ A, atPt s i = i

/-- No positive value of a map fixing the roots can cross a root cut. -/
theorem cut {A : Set X} {s : M b X} (hb : b) (hs : FixAll A s)
    {r i : X} (hr : r ∈ A) (hi : atPt s i ≠ ⊥) :
    r ≤ atPt s i ↔ r ≤ i := by
  refine ⟨fun h => h.trans (down _ _),fun h => ?_⟩
  exact (hs r hr).ge.trans (s.property.2 hb h hi)

/-- A live root with no spare point cannot have any other preimage. -/
theorem isolated {A : Set X} {s : M b X} (hs : FixAll A s)
    {z : X} (hz : z ∈ A) (hne : z ≠ ⊥) (hn : ¬Spare b A z) (i : X) :
    atPt s i = z ↔ i = z := by
  constructor
  · intro he
    have hzi := he.ge.trans (down s i)
    rcases hzi.eq_or_lt with h | h
    · exact h.symm
    · exact (hn ⟨i,h,fun hi => h.ne (he.symm.trans (hs i hi)),fun hb _ hr hl =>
        ((cut hb hs hr (show atPt s i ≠ ⊥ by rw [he]; exact hne)).mpr hl).trans he.le⟩).elim
  · rintro rfl
    exact hs _ hz

/-- c labels a block by its minimum. A is the exact set of available outputs. -/
structure Config (b : Prop) (A : Set X) (c : X → X) : Prop where
  le : ∀ i, c i ≤ i
  root : ∀ i, c i ∈ A
  idem : ∀ i, c (c i) = c i
  trim : ∀ z ∈ A, ∃ i, z ≤ c i
  gap : b → ∀ ⦃i⦄, c i ≠ ⊥ → ∀ r ∈ A, r ≤ i → r ≤ c i
  spare : ∀ z ∈ A, c z ≠ z → Spare b A z

namespace Config

variable {A : Set X} {c : X → X}

theorem bottom (h : Config b A c) : c ⊥ = ⊥ := le_bot_iff.mp (h.le _)

theorem bot_mem (h : Config b A c) : ⊥ ∈ A := h.bottom ▸ h.root ⊥

theorem legal (h : Config b A c) : Legal b c :=
  ⟨h.le, fun hb i _ hij hj => h.gap hb hj _ (h.root i) ((h.le i).trans hij)⟩

theorem dead (h : Config b A c) (hb : b) {z : X} (hz : z ∈ A)
    (hd : c z ≠ z) : c z = ⊥ := by
  by_contra hn
  exact hd (le_antisymm (h.le _) (h.gap hb hn _ hz le_rfl))

end Config

def Domain (A : Set X) (c : X → X) (x : M b X) : Prop :=
  (∀ i, atPt x i ∈ A) ∧ ∀ i, atPt x (c i) = atPt x i

def arrow (b : Prop) (A : Set X) (c d : X → X) : Graph (M b X) :=
  ⟨fun x y => Domain A c x ∧ ∀ i, atPt x (d i) = atPt y i⟩

end RegChain
