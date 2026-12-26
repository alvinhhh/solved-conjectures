import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-! The chain lists use the restriction of a common linear order on vertices.
Different chains need no order compatibility. Distinct vertices can have distance zero. -/

noncomputable section
namespace ChainSweep

variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V]

def Precedes (π : Fin k → V → ℝ) (i : Fin k) (x y : V) : Prop :=
  (∀ j, π i x - π j x ≤ π i y - π j y) ∧
  ((∀ j, π i x - π j x = π i y - π j y) → π 0 x ≤ π 0 y)

structure Config (k : ℕ) [NeZero k] (V : Type) [LinearOrder V] where
  chain : V → Fin k
  π : Fin k → V → ℝ
  ordered : ∀ {i x y}, chain x = i → chain y = i → x < y →
    Precedes π i x y ∧ ¬ (∀ j, π j x = π j y)

namespace Config
variable (F : Config k V)

def p (i j : Fin k) (x : V) := F.π i x - F.π j x

def len (x y : V) := Finset.univ.sup' Finset.univ_nonempty (fun i => F.π i y - F.π i x)

def d (x y : V) := F.len x y + F.len y x

theorem le_len (i : Fin k) (x y : V) : F.π i y - F.π i x ≤ F.len x y :=
  Finset.le_sup' (fun j => F.π j y - F.π j x) (Finset.mem_univ i)

theorem len_attained (x y : V) : ∃ i, F.len x y = F.π i y - F.π i x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin k)))
    Finset.univ_nonempty (fun j => F.π j y - F.π j x)
  exact ⟨i, hi⟩

theorem len_triangle (x y z : V) : F.len x z ≤ F.len x y + F.len y z := by
  obtain ⟨i, hi⟩ := F.len_attained x z
  linarith only [hi, F.le_len i x y, F.le_len i y z]

theorem d_comm (x y : V) : F.d x y = F.d y x := add_comm _ _

@[simp] theorem d_self (x : V) : F.d x x = 0 := by
  obtain ⟨i, hi⟩ := F.len_attained x x
  simp [d, hi]

theorem d_triangle (x y z : V) : F.d x z ≤ F.d x y + F.d y z := by
  unfold d
  linarith only [F.len_triangle x y z, F.len_triangle z y x]

theorem p_le_d (i j : Fin k) (x y : V) : F.p i j y - F.p i j x ≤ F.d x y := by
  unfold d p
  linarith only [F.le_len i x y, F.le_len j y x]

theorem d_nonneg (x y : V) : 0 ≤ F.d x y := by
  simpa [p] using F.p_le_d 0 0 x y

/-- The difference of the two extreme potential increments is attained by a pair. -/
theorem d_attained (x y : V) : ∃ i j, F.d x y = F.p i j y - F.p i j x := by
  obtain ⟨i, hi⟩ := F.len_attained x y
  obtain ⟨j, hj⟩ := F.len_attained y x
  refine ⟨i, j, ?_⟩
  unfold d p
  linarith only [hi, hj]

theorem own_mono {i : Fin k} {x y : V} (hx : F.chain x = i) (hy : F.chain y = i)
    (h : x ≤ y) (j : Fin k) : F.p i j x ≤ F.p i j y := by
  rcases h.eq_or_lt with rfl | hxy
  · exact le_rfl
  exact (F.ordered hx hy hxy).1.1 j

theorem own_len {i : Fin k} {x y : V} (hx : F.chain x = i) (hy : F.chain y = i)
    (h : x ≤ y) : F.len x y = F.π i y - F.π i x := by
  refine le_antisymm ?_ (F.le_len i x y)
  obtain ⟨j, hj⟩ := F.len_attained x y
  have hm := F.own_mono hx hy h j
  unfold p at hm
  linarith only [hm, hj]

theorem own_attained {i : Fin k} {x y : V} (hx : F.chain x = i) (hy : F.chain y = i)
    (h : x ≤ y) : ∃ j, F.d x y = F.p i j y - F.p i j x := by
  obtain ⟨j, hj⟩ := F.len_attained y x
  refine ⟨j, ?_⟩
  unfold d p
  linarith only [F.own_len hx hy h, hj]

/-- CQW (36) for chain vertices. -/
theorem between {i : Fin k} {x y z : V} (hx : F.chain x = i) (hy : F.chain y = i)
    (hz : F.chain z = i) (hxy : x ≤ y) (hyz : y ≤ z) : F.d x y ≤ F.d x z := by
  obtain ⟨j, hj⟩ := F.own_attained hx hy hxy
  linarith only [hj, F.own_mono hy hz hyz j, F.p_le_d i j x z]

def Meets (X : Finset V) (i : Fin k) := ∃ x ∈ X, F.chain x = i

def Before (U W : Finset V) (i : Fin k) :=
  ∀ ⦃u⦄, u ∈ U → F.chain u = i → ∀ ⦃w⦄, w ∈ W → F.chain w = i → u < w

/-- Pointwise form of strict separation by eight times the larger diameter. -/
structure Apart (U W : Finset V) : Prop where
  left : ∀ ⦃u⦄, u ∈ U → ∀ ⦃w⦄, w ∈ W → ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
    8 * F.d x y < F.d u w
  right : ∀ ⦃u⦄, u ∈ U → ∀ ⦃w⦄, w ∈ W → ∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W →
    8 * F.d x y < F.d u w

variable {F} {X U W U' W' : Finset V} {i j : Fin k}

theorem Before.shrink (h : F.Before U W i) (hu : U' ⊆ U) (hw : W' ⊆ W) :
    F.Before U' W' i := fun _ x hx _ y hy => h (hu x) hx (hw y) hy

theorem Apart.swap (h : F.Apart U W) : F.Apart W U where
  left := fun _ w _ u _ x _ y => (h.right u w x y).trans_eq (F.d_comm _ _)
  right := fun _ w _ u _ x _ y => (h.left u w x y).trans_eq (F.d_comm _ _)

theorem Apart.shrink (h : F.Apart U W) (hu : U' ⊆ U) (hw : W' ⊆ W) :
    F.Apart U' W' where
  left := fun _ u _ w _ x _ y => h.left (hu u) (hw w) (hu x) (hu y)
  right := fun _ u _ w _ x _ y => h.right (hu u) (hw w) (hw x) (hw y)

theorem Apart.orient (a : F.Apart U W) {u w : V} (hu : u ∈ U) (hi : F.chain u = i)
    (hw : w ∈ W) (hj : F.chain w = i) (huw : u ≤ w) : F.Before U W i := by
  intro x hx hxi y hy hyi
  have hxw : x < w := by
    by_contra! h
    linarith only [F.between hi hj hxi huw h, a.left hu hw hu hx, F.d_nonneg u x]
  by_contra! h
  have hb := F.between hyi hxi hj h hxw.le
  rw [F.d_comm y x] at hb
  linarith only [hb, a.right hx hy hy hw, F.d_nonneg y w]

theorem Apart.direction (a : F.Apart U W) (i : Fin k) : F.Before U W i ∨ F.Before W U i := by
  by_cases hu : F.Meets U i
  · by_cases hw : F.Meets W i
    · obtain ⟨u, hu, hui⟩ := hu
      obtain ⟨w, hw, hwi⟩ := hw
      rcases le_total u w with h | h
      · exact .inl (a.orient hu hui hw hwi h)
      · exact .inr (a.swap.orient hw hwi hu hui h)
    · exact .inr (fun w h hi => (hw ⟨w, h, hi⟩).elim)
  · exact .inl (fun u h hi => (hu ⟨u, h, hi⟩).elim)

end Config
end ChainSweep

#print axioms ChainSweep.Config.d_attained
#print axioms ChainSweep.Config.between
#print axioms ChainSweep.Config.Apart.direction
