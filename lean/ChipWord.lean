import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-! Fixed-priority chip firing with loops, parallel edges and integer piles.
Only the first n letters are read. Priority is the linear order on vertices. -/

open Finset
namespace PriorityChip

variable {V : Type*} [Fintype V] [LinearOrder V] (A : V → V → ℕ)

def degree (v : V) : ℤ := ∑ u, (A v u : ℤ)

def delta (u v : V) : ℤ := A u v - if v = u then degree A u else 0

def first (x : V → ℤ) (u : V) : Prop :=
  degree A u ≤ x u ∧ ∀ v, v < u → x v < degree A v

theorem deterministic {x : V → ℤ} {u v : V} (hu : first A x u) (hv : first A x v) :
    u = v := by
  exact le_antisymm (le_of_not_gt fun h => (hu.2 v h).not_ge hv.1)
    (le_of_not_gt fun h => (hv.2 u h).not_ge hu.1)

/-- A nonconstant periodic trajectory of least period n with the indicated
first state and prescribed first-priority firings. -/
def Orbit (n : ℕ) (w : ℕ → V) (x : V → ℤ) : Prop :=
  1 < n ∧ ∃ c : ℕ → V → ℤ, c 0 = x ∧
    (∀ t, t ≤ n → ∀ v, 0 ≤ c t v) ∧
    (∀ t, t < n → first A (c t) (w t) ∧ ∀ v, c (t+1) v = c t v + delta A (w t) v) ∧
    c n = x ∧ ∀ t, 0 < t → t < n → c t ≠ x

def change (w : ℕ → V) (t : ℕ) (v : V) : ℤ := ∑ s ∈ range t, delta A (w s) v

def Closed (n : ℕ) (w : ℕ → V) : Prop :=
  1 < n ∧ (∀ v, change A w n v = 0) ∧
    ∀ t, 0 < t → t < n → ∃ v, change A w t v ≠ 0

/-- Independent constraints on each starting pile. -/
def Admissible (n : ℕ) (w : ℕ → V) (x : V → ℤ) : Prop :=
  (∀ v, 0 ≤ x v) ∧
    (∀ t, t < n → degree A (w t) ≤ x (w t) + change A w t (w t)) ∧
    (∀ t, t < n → ∀ v, v < w t → x v + change A w t v < degree A v)

theorem change_step (w : ℕ → V) (t : ℕ) (v : V) :
    change A w (t+1) v = change A w t v + delta A (w t) v :=
  sum_range_succ _ _

private theorem legal_nonnegative (x : V → ℤ) (u : V) (hx : ∀ v, 0 ≤ x v)
    (hu : first A x u) (v : V) : 0 ≤ x v + delta A u v := by
  unfold delta
  by_cases hv : v = u
  · subst v
    rw [ite_eq_left rfl]
    have := hu.1
    omega
  · rw [ite_eq_right hv]
    have := hx v
    omega

theorem all_starts (n : ℕ) (w : ℕ → V) (x : V → ℤ) :
    Orbit A n w x ↔ Closed A n w ∧ Admissible A n w x := by
  constructor
  · rintro ⟨hn,c,h₀,hp,hstep,hend,hmin⟩
    have hc : ∀ t, t ≤ n → ∀ v, c t v = x v + change A w t v := by
      intro t ht
      induction t with
      | zero => simp [h₀,change]
      | succ t ih =>
        intro v
        rw [(hstep t ht).2 v, ih (by omega), change_step, add_assoc]
    refine ⟨⟨hn,?_,?_⟩,?_,?_,?_⟩
    · intro v
      have e := hc n le_rfl v
      rw [hend] at e
      omega
    · intro t h ht
      by_contra! e
      exact hmin t h ht (funext fun v => by rw [hc t ht.le, e, add_zero])
    · rw [← h₀]
      exact hp 0 (Nat.zero_le _)
    · intro t ht
      rw [← hc t ht.le]
      exact (hstep t ht).1.1
    · intro t ht v hv
      rw [← hc t ht.le]
      exact (hstep t ht).1.2 v hv
  · rintro ⟨⟨hn,hend,hmin⟩,hx,hle,hearly⟩
    let c := fun t v => x v + change A w t v
    have he (t : ℕ) (ht : t < n) : first A (c t) (w t) := ⟨hle t ht,hearly t ht⟩
    have hs (t : ℕ) (v : V) : c (t+1) v = c t v + delta A (w t) v := by
      simp only [c,change_step,add_assoc]
    have h₀ : c 0 = x := by ext v; simp [c,change]
    refine ⟨hn,c,h₀,?_,fun t ht => ⟨he t ht,hs t⟩,?_,?_⟩
    · intro t ht
      induction t with
      | zero => rw [h₀]; exact hx
      | succ t ih =>
        intro v
        rw [hs]
        exact legal_nonnegative A _ _ (ih (by omega)) (he t ht) v
    · exact funext fun v => by simp [c,hend]
    · intro t ht hlt eq
      obtain ⟨v,hv⟩ := hmin t ht hlt
      have h : x v + change A w t v = x v := congrFun eq v
      exact hv (by omega)

end PriorityChip

#print axioms PriorityChip.degree
#print axioms PriorityChip.delta
#print axioms PriorityChip.first
#print axioms PriorityChip.deterministic
#print axioms PriorityChip.Orbit
#print axioms PriorityChip.change
#print axioms PriorityChip.Closed
#print axioms PriorityChip.Admissible
#print axioms PriorityChip.change_step
#print axioms PriorityChip.all_starts
