import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Abel

/-! Normalized tiling complements on each quotient, represented by their
full inverse images in the original group. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H K L : AddSubgroup G} {A B D : Set G}

def per (A : Set G) : AddSubgroup G where
  carrier := {u | ∀ x, x + u ∈ A ↔ x ∈ A}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc, hb (x + a), ha x]
  neg_mem' := by
    intro a ha x
    simpa only [add_assoc, neg_add_cancel, add_zero] using (ha (x + -a)).symm

def spread (H : AddSubgroup G) (A : Set G) : Set G :=
  {x | ∃ a ∈ A, x - a ∈ H}

def phase (H : AddSubgroup G) (A : Set G) : AddSubgroup G := per (spread H A)

def Thin (H K : AddSubgroup G) (A : Set G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a - b ∈ K → a - b ∈ H

structure Cover (H : AddSubgroup G) (A B : Set G) : Prop where
  zero : (0 : G) ∈ B
  stable : H ≤ per B
  covers : ∀ x, ∃ a ∈ A, x - a ∈ B
  unique : ∀ x, ∀ a ∈ A, ∀ b ∈ A, x - a ∈ B → x - b ∈ B → a - b ∈ H

def codes (H : AddSubgroup G) (A : Set G) : Set (Set G) := {B | Cover H A B}

noncomputable def count (H : AddSubgroup G) (A : Set G) := Nat.card (codes H A)

def common (H : AddSubgroup G) (A : Set G) : AddSubgroup G where
  carrier := {u | ∀ B, Cover H A B → u ∈ per B}
  zero_mem' := fun B _ => (per B).zero_mem
  add_mem' := fun {_x _y} hx hy B h => (per B).add_mem (hx B h) (hy B h)
  neg_mem' := fun {_x} hx B h => (per B).neg_mem (hx B h)

theorem per_add {x u : G} (h : u ∈ per A) (hx : x ∈ A) : x + u ∈ A := (h x).mpr hx

theorem le_per_iff : H ≤ per A ↔ ∀ x ∈ A, ∀ u ∈ H, x + u ∈ A := by
  constructor
  · exact fun _h _ hx _ hu => per_add (_h hu) hx
  · intro h a ha x
    refine ⟨fun hx => ?_, fun hx => h x hx a ha⟩
    simpa only [add_assoc, add_neg_cancel, add_zero] using h (x + a) hx (-a) (H.neg_mem ha)

theorem move_mem (h : H ≤ per A) {x y : G} (hy : y ∈ A) (he : x - y ∈ H) :
    x ∈ A := by
  simpa only [show y + (x - y) = x by abel] using per_add (h he) hy

theorem self_spread (H : AddSubgroup G) (A : Set G) : A ⊆ spread H A :=
  fun x hx => ⟨x,hx,by rw [sub_self]; exact H.zero_mem⟩

theorem spread_le (h : H ≤ per A) : spread H A ⊆ A := by
  rintro x ⟨y,hy,he⟩
  exact move_mem h hy he

theorem le_phase (H : AddSubgroup G) (A : Set G) : H ≤ phase H A := by
  apply le_per_iff.mpr
  rintro x ⟨y,hy,he⟩ z hz
  refine ⟨y,hy,?_⟩
  rw [show x + z - y = x - y + z by abel]
  exact H.add_mem he hz

theorem absorb (h : K ≤ phase H A) {a k : G} (ha : a ∈ A) (hk : k ∈ K) :
    ∃ b ∈ A, a + k - b ∈ H := per_add (h hk) (self_spread H A ha)

theorem le_common (H : AddSubgroup G) (A : Set G) : H ≤ common H A :=
  fun _ hx _ hc => hc.stable hx

theorem Cover.thin (h : Cover H A B) (p : K ≤ per B) : Thin H K A := by
  intro a ha b hb e
  have he := per_add (p e) h.zero
  rw [zero_add] at he
  exact h.unique a a ha b hb (by rw [sub_self]; exact h.zero) he

theorem common_thin (h : (codes H A).Nonempty) : Thin H (common H A) A := by
  obtain ⟨B,hB⟩ := h
  exact Cover.thin hB (fun _ hx => hx B hB)

theorem Cover.enlarge (h : Cover H A B) (hk : H ≤ K) (p : K ≤ per B) :
    Cover K A B :=
  ⟨h.zero,p,h.covers,fun x a ha b hb ea eb => hk (h.unique x a ha b hb ea eb)⟩

theorem Cover.restrict (h : Cover K A B) (hk : H ≤ K) (inj : Thin H K A) :
    Cover H A B :=
  ⟨h.zero,hk.trans h.stable,h.covers,
    fun x a ha b hb ea eb => inj a ha b hb (h.unique x a ha b hb ea eb)⟩

theorem codes_le (hk : H ≤ K) (inj : Thin H K A) : codes K A ⊆ codes H A :=
  fun _ hc => Cover.restrict hc hk inj

theorem codes_eq (hk : H ≤ K) (inj : Thin H K A) :
    codes H A = codes K A ↔ K ≤ common H A := by
  constructor
  · intro h x hx B hb
    have hB : B ∈ codes K A := h ▸ (show B ∈ codes H A from hb)
    exact Cover.stable hB hx
  · intro h
    exact Set.Subset.antisymm (fun B hB => Cover.enlarge hB hk (fun _ hx => h hx B hB))
      (codes_le hk inj)


end SharpSeries
