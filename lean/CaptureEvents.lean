import FreshPlay
import Mathlib.Data.Finset.Max

/-! A common deletion model. An event is either an opening, or in the
growing rule another visit by an already opened center. Distance values are
integers. The least eligible radius may have many events in any order. -/
noncomputable section
open Finset
open ThreeCenters
namespace CaptureEvents

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

def threshold (n k : ℕ) := (n + (k-1)) / k

theorem short_iff {n k j : ℕ} (hk : 0 < k) :
    j < threshold n k ↔ k*j < n := by
  rw [threshold,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hk,Nat.add_mul,Nat.one_mul,Nat.mul_comm j]
  omega

def eligible (d : I → X → ℕ) (q : ℕ) (growing : Bool)
    (T opened : Finset X) (W : Finset I) (a : X) (r : ℕ) :=
  a ∈ T ∧ if a ∈ opened then growing = true ∧ (captureBall d W a r).Nonempty
    else q ≤ (captureBall d W a r).card

/-- At a chosen radius remove every remaining voter reached by this ball.
If there is a tie the ordering can depend on the entire history. -/
inductive Sweep (d : I → X → ℕ) (q : ℕ) (growing : Bool) (T D : Finset X) :
    Finset X → Finset I → Prop where
  | done {O W} (few : W.card < q) (complete : O ⊆ D) : Sweep d q growing T D O W
  | event {O W a r}
      (now : eligible d q growing T O W a r)
      (first : ∀ b t, eligible d q growing T O W b t → r ≤ t)
      (next : Sweep d q growing T D (insert a O) (W \ captureBall d W a r)) :
      Sweep d q growing T D O W

/-- The current pool is restricted to the old centers and one proposal. -/
def choose (d : I → X → ℕ) (k : ℕ) (W : Finset I) (T D : Finset X) :=
  D.card = k ∧ D ⊆ T ∧
    ((∃ f : I → X, (∀ i ∈ W, f i ∈ T ∧ ∀ z ∈ T, d i (f i) ≤ d i z) ∧
      ∀ a ∈ T, a ∉ D → k*(W.filter fun i => f i = a).card < W.card) ∨
      ∃ growing, Sweep d (threshold W.card k) growing T D ∅ W)

variable {d : I → X → ℕ} {q : ℕ} {grow : Bool} {T D O : Finset X} {U : Finset I}

theorem Sweep.kept (s : Sweep d q grow T D O U) : O ⊆ D := by
  induction s with
  | done _ sub => exact sub
  | event _ _ _ ih => exact (subset_insert _ _).trans ih

theorem Sweep.trace (s : Sweep d q grow T D O U) : GCTrace d q T D O U := by
  induction s with
  | done few _ => exact .stop few
  | @event O W a r now first next ih =>
    refine .capture (a:=a) (s:=r) now.1 (next.kept (mem_insert_self _ _))
      sdiff_subset ?_ ?_ ?_ ih
    · intro i hi hn
      have hx : i ∈ captureBall d W a r := by
        by_contra h
        exact hn (mem_sdiff.mpr ⟨hi,h⟩)
      exact (mem_filter.mp hx).2
    · intro h
      simpa only [h,ite_false] using now.2
    · intro b hb miss t lt
      have hn : b ∉ O := fun h => miss (next.kept (mem_insert_of_mem h))
      by_contra! h
      exact lt.not_ge (first b t ⟨hb,by simpa only [hn,ite_false] using h⟩)

theorem fresh_choice {m e : ℕ} {V : Fresh.Crowd} {T D : Fresh.Panel}
    (h : choose (Fresh.cost m) (e+3) V T D) :
    Fresh.reply m (Fresh.quota e V.card) T D V := by
  rcases h.2.2 with ⟨f,hf,small⟩|⟨g,hs⟩
  · left
    refine ⟨f,hf,fun z hz hn => ?_⟩
    exact (short_iff (k:=e+3) (by omega)).2 (small z hz hn)
  · exact Or.inr hs.trace

end CaptureEvents

#print axioms CaptureEvents.threshold
#print axioms CaptureEvents.short_iff
#print axioms CaptureEvents.eligible
#print axioms CaptureEvents.Sweep
#print axioms CaptureEvents.choose
#print axioms CaptureEvents.Sweep.kept
#print axioms CaptureEvents.Sweep.trace
#print axioms CaptureEvents.fresh_choice
