import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Runs in the first n positions of a word. All intervals are half-open. -/
namespace RunLength
open Finset
variable {α : Type*}

/-- The factor on [a,b) has period p. -/
def Period (w : ℕ → α) (a b p : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i + p < b → w i = w (i+p)

structure Segment where
  a : ℕ
  b : ℕ
  p : ℕ
  deriving DecidableEq

/-- The two boundary inequalities say that period p cannot extend by one letter. -/
structure IsRun (w : ℕ → α) (n : ℕ) (r : Segment) : Prop where
  pos : 0 < r.p
  room : r.a + 2 * r.p ≤ r.b
  bound : r.b ≤ n
  per : Period w r.a r.b r.p
  least : ∀ j : ℕ, 0 < j → Period w r.a r.b j → r.p ≤ j
  left : 0 < r.a → w (r.a-1) ≠ w (r.a-1+r.p)
  right : r.b < n → w (r.b-r.p) ≠ w r.b

/-- A length-p block admits no nontrivial cyclic shift. The two equalities give the
nonwrapping and wrapping parts of the shift. -/
def Primitive (w : ℕ → α) (i p : ℕ) : Prop :=
  ∀ j k : ℕ, 0 < j → 0 < k → j+k = p →
    (∀ t < k, w (i+t) = w (i+j+t)) →
    (∀ t < j, w (i+t) = w (i+k+t)) → False

structure Square (w : ℕ → α) (i p : ℕ) : Prop where
  two : 2 ≤ p
  same : ∀ t < p, w (i+t) = w (i+p+t)
  prim : Primitive w i p

/-- A suffix ranking. Reversing the entire order preserves these properties. -/
structure SuffixOrder (w : ℕ → α) (n : ℕ) (s : ℕ → ℤ) : Prop where
  sep : ∀ i j : ℕ, i ≤ n → j ≤ n → s i = s j → i = j
  cancel : ∀ i j : ℕ, i < n → j < n → w i = w j →
    (s i < s j ↔ s (i+1) < s (j+1))
  between : ∀ i j k : ℕ, i < n → j < n → k < n →
    s i < s j → s j < s k → w i = w k → w i = w j

variable {w : ℕ → α} {n : ℕ} {r : Segment}

lemma IsRun.bounds (h : IsRun w n r) :
    r.a < r.b ∧ r.b ≤ n ∧ 0 < r.p ∧ r.a + 2 * r.p ≤ r.b :=
  ⟨by have := h.room; have := h.pos; omega, h.bound, h.pos, h.room⟩

noncomputable def runs (w : ℕ → α) (n : ℕ) : Finset Segment := by
  classical
  let u := range (n+1)
  exact ((u ×ˢ u ×ˢ u).image (fun t => Segment.mk t.1 t.2.1 t.2.2)).filter (IsRun w n)

lemma mem_runs : r ∈ runs w n ↔ IsRun w n r := by
  classical
  unfold runs
  simp only [mem_filter, and_iff_right_iff_imp]
  intro hr
  obtain ⟨ha, hb, hp, hroom⟩ := hr.bounds
  exact mem_image.mpr ⟨(r.a,r.b,r.p), by simp only [mem_product, mem_range]; omega, rfl⟩

noncomputable def total (w : ℕ → α) (n : ℕ) : ℕ :=
  ∑ r ∈ runs w n, (r.b - r.a)

end RunLength
