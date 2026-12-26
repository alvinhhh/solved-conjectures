import ChainSweepGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep

variable {k : ℕ} {V : Type}

/-- A cycle is coded by one total map. Its fixed points do not belong to the cycle. -/
def moved (σ : Fin k → Fin k) := Finset.univ.filter fun i => σ i ≠ i

@[simp] theorem mem_moved {σ : Fin k → Fin k} {i : Fin k} :
    i ∈ moved σ ↔ σ i ≠ i := by simp [moved]

structure Cycle (σ : Fin k → Fin k) : Prop where
  two : 2 ≤ (moved σ).card
  bij : Function.Bijective σ
  orbit : ∀ i ∈ moved σ, ∀ j ∈ moved σ, ∃ n : ℕ, σ^[n] i = j
  period : ∀ i ∈ moved σ, σ^[(moved σ).card] i = i

variable {σ : Fin k → Fin k}

theorem Cycle.stays (h : Cycle σ) (t : ℕ) (i : Fin k) :
    σ^[t] i ∈ moved σ ↔ i ∈ moved σ := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [mem_moved, ne_eq, h.bij.1.eq_iff]

theorem Cycle.reindex (h : Cycle σ) (t : ℕ) (g : Fin k → ℝ) :
    ∑ i ∈ moved σ, g (σ^[t] i) = ∑ i ∈ moved σ, g i :=
  Finset.sum_bijective _ (h.bij.iterate t) (fun i => (h.stays t i).symm) (fun _ _ => rfl)

/-- Endpoints off the support of the chosen cycle play no role. -/
structure Entry (k : ℕ) (V : Type) where
  set : Finset V
  first : Fin k → V
  last : Fin k → V

namespace Config
variable [NeZero k] [LinearOrder V] (F : Config k V)

def InRange (X : Finset V) (i : Fin k) (v : V) :=
  ∃ x ∈ X, F.chain x = i ∧ Precedes F.π i x v ∧
  ∃ y ∈ X, F.chain y = i ∧ Precedes F.π i v y

def Selector (X : Finset V) (A : Set (Fin k)) :=
  ∃ (L : V → ℝ) (θ : Fin k → ℝ),
    (∀ x ∈ X, ∀ y ∈ X, L y - L x ≤ F.len x y) ∧
    ∀ i ∈ A, ∀ v ∈ X, F.InRange X i v → L v = F.π i v + θ i

def Sortable (X : Finset V) :=
  ∃ c : Fin k → Bool, ∀ b : Bool, F.Selector X {i | c i = b}

def Ends (Y : Entry k V) (i : Fin k) :=
  Y.first i ∈ Y.set ∧ F.chain (Y.first i) = i ∧
  Y.last i ∈ Y.set ∧ F.chain (Y.last i) = i ∧
  ∀ x ∈ Y.set, F.chain x = i → Y.first i ≤ x ∧ x ≤ Y.last i

def deficit (σ : Fin k → Fin k) (Y : Entry k V) :=
  ∑ i ∈ moved σ, (F.len (Y.first i) (Y.last (σ i)) - F.len (Y.first i) (Y.last i))

def Cheaper (σ : Fin k → Fin k) (Y : Entry k V) :=
  (∀ i ∈ moved σ, F.Ends Y i) ∧ F.deficit σ Y < 0

/-- CQW Lemma 7.1, stated separately from the counting argument. -/
def SelectorCriterion :=
  ∀ (X : Finset V) (A : Set (Fin k)), (¬ ∃ σ, ∃ Y : Entry k V, Y.set = X ∧ Cycle σ ∧ (∀ i ∈ moved σ, i ∈ A) ∧ F.Cheaper σ Y) →
    F.Selector X A

variable {F} {X U : Finset V} {i : Fin k} {Y Z : Entry k V}

theorem Sortable.shrink (h : F.Sortable X) (hu : U ⊆ X) : F.Sortable U := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun b => ?_⟩
  obtain ⟨L, θ, hL, hθ⟩ := hc b
  refine ⟨L, θ, fun x hx y hy => hL x (hu hx) y (hu hy), ?_⟩
  rintro i hi v hv ⟨x, hx, hxi, h₁, y, hy, hyi, h₂⟩
  exact hθ i hi v (hu hv) ⟨x, hu hx, hxi, h₁, y, hu hy, hyi, h₂⟩

theorem sortable_empty (F : Config k V) : F.Sortable ∅ := by
  refine ⟨fun _ => false, fun _ => ⟨F.π 0, fun _ => 0, ?_, ?_⟩⟩ <;> simp

theorem sortable_zero (h : ∀ x ∈ X, ∀ y ∈ X, F.d x y ≤ 0) : F.Sortable X := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact F.sortable_empty
  refine ⟨fun _ => false, fun _ => ⟨F.π 0, fun i => F.p 0 i o,
    fun x _ y _ => F.le_len 0 x y, ?_⟩⟩
  intro i _ v hv _
  have h₁ := F.p_le_d 0 i o v
  have h₂ := F.p_le_d i 0 o v
  unfold p at h₁ h₂ ⊢
  linarith only [h₁, h₂, h o ho v hv]

theorem obstruction (law : F.SelectorCriterion) (h : ¬ F.Sortable X) (c : Fin k → Bool) :
    ∃ σ, ∃ Y : Entry k V, Y.set = X ∧ Cycle σ ∧
      (∀ i ∈ moved σ, ∀ j ∈ moved σ, c i = c j) ∧ F.Cheaper σ Y := by
  by_contra hn
  apply h
  refine ⟨c, fun b => law X {i | c i = b} ?_⟩
  rintro ⟨σ, Y, eq, cyc, sub, neg⟩
  exact hn ⟨σ, Y, eq, cyc, fun i hi j hj =>
    (show c i = b from sub i hi).trans (show c j = b from sub j hj).symm, neg⟩

theorem Ends.meets (h : F.Ends Y i) : F.Meets Y.set i :=
  ⟨Y.first i, h.1, h.2.1⟩

theorem Ends.len (h : F.Ends Y i) :
    F.len (Y.first i) (Y.last i) = F.π i (Y.last i) - F.π i (Y.first i) :=
  F.own_len h.2.1 h.2.2.2.1 (h.2.2.2.2 _ h.1 h.2.1).2

def Follows (F : Config k V) (σ : Fin k → Fin k) (Y Z : Entry k V) :=
  ∀ i ∈ moved σ, F.Before Y.set Z.set i

/-- Potential difference between the current and starting chain, summed over starts. -/
def balance (F : Config k V) (σ : Fin k → Fin k) (t : ℕ) (f : Fin k → V) :=
  ∑ i ∈ moved σ, F.p (σ^[t] i) i (f (σ^[t] i))

theorem balance_gap (hs : Cycle σ) (t : ℕ) (ey : ∀ i ∈ moved σ, F.Ends Y i)
    (ez : ∀ i ∈ moved σ, F.Ends Z i) (ord : F.Follows σ Y Z) :
    F.balance σ t Y.last ≤ F.balance σ t Z.first := by
  apply Finset.sum_le_sum
  intro i hi
  have hm := (hs.stays t i).mpr hi
  have a := ey _ hm
  have b := ez _ hm
  exact F.own_mono a.2.2.2.1 b.2.1 (ord _ hm a.2.2.1 a.2.2.2.1 b.1 b.2.1).le i

end Config
end ChainSweep

#print axioms ChainSweep.Config.Sortable.shrink
#print axioms ChainSweep.Config.sortable_zero
#print axioms ChainSweep.Config.obstruction
#print axioms ChainSweep.Config.balance_gap
