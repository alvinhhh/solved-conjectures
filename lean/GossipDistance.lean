import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Find

namespace Gossip

private inductive Walk {V : Type} (R : V → V → Prop) : ℕ → V → V → Prop
  | zero (x : V) : Walk R 0 x x
  | succ {n : ℕ} {s y x : V} : Walk R n s y → R y x → Walk R (n + 1) s x

private theorem walk_of_reachable {V : Type} {R : V → V → Prop} {s x : V}
    (h : Relation.ReflTransGen R s x) : ∃ n, Walk R n s x := by
  induction h with
  | refl => exact ⟨0, Walk.zero _⟩
  | tail h hR ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Walk.succ hn hR⟩

private theorem walk_last {V : Type} {R : V → V → Prop} {n : ℕ} {s x : V}
    (h : Walk R n s x) :
    (n = 0 ∧ s = x) ∨ ∃ k y, n = k + 1 ∧ Walk R k s y ∧ R y x := by
  cases h with
  | zero x => exact Or.inl ⟨rfl, rfl⟩
  | succ h hR => exact Or.inr ⟨_, _, rfl, h, hR⟩

theorem rooted_rank {V : Type} (R : V → V → Prop) (S : V → Prop) :
    ∃ d : V → ℕ, ∀ x,
      (∃ s, S s ∧ Relation.ReflTransGen R s x) →
        S x ∨ ∃ y, R y x ∧ d y < d x := by
  classical
  let P : V → ℕ → Prop := fun x n => ∃ s, S s ∧ Walk R n s x
  let d : V → ℕ := fun x => if h : ∃ n, P x n then Nat.find h else 0
  refine ⟨d, ?_⟩
  intro x hx
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨n, hn⟩ := walk_of_reachable hsx
  have hex : ∃ n, P x n := ⟨n, s, hs, hn⟩
  have hspec : P x (d x) := by
    dsimp only [d]
    rw [dite_eq_left hex]
    exact Nat.find_spec hex
  obtain ⟨s, hs, hw⟩ := hspec
  rcases walk_last hw with ⟨_, heq⟩ | ⟨k, y, heq, hwy, hR⟩
  · exact Or.inl (heq ▸ hs)
  · refine Or.inr ⟨y, hR, ?_⟩
    have hey : ∃ n, P y n := ⟨k, s, hs, hwy⟩
    have hdy : d y ≤ k := by
      dsimp only [d]
      rw [dite_eq_left hey]
      exact Nat.find_min' hey ⟨s, hs, hwy⟩
    rw [heq]
    exact Nat.lt_succ_of_le hdy

end Gossip

#print axioms Gossip.rooted_rank
