import GossipPaths
import GossipDistance

namespace Gossip
namespace Calls

open Relation

/-- Restrict the edges to reachable senders, so a smaller rank gives a
predecessor to which the same argument applies. -/
private theorem ranks {V : Type} (R : Arcs V) (r : V) :
    ∃ d : V → ℕ, ∀ x, ReflTransGen R r x →
      x = r ∨ ∃ y, R y x ∧ ReflTransGen R r y ∧ d y < d x := by
  let F : Arcs V := fun y x => R y x ∧ ReflTransGen R r y
  obtain ⟨d, hd⟩ := rooted_rank F (fun x => x = r)
  refine ⟨d, ?_⟩
  intro x hx
  have hf : ReflTransGen F r x := by
    induction hx with
    | refl => exact .refl
    | tail hp he ih => exact ih.tail ⟨he, hp⟩
  rcases hd x ⟨r, rfl, hf⟩ with h | ⟨y, ⟨he, hy⟩, hlt⟩
  · exact .inl h
  · exact .inr ⟨y, he, hy, hlt⟩

private theorem rank_bound {V : Type} [Fintype V] (d : V → ℕ) :
    ∃ M, ∀ x, d x ≤ M := by
  classical
  have bound (s : Finset V) : ∃ M, ∀ x ∈ s, d x ≤ M := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
    | @insert a s _ ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨M + d a, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hs
      · exact Nat.le_add_left _ _
      · exact Nat.le_trans (hM x hs) (Nat.le_add_right _ _)
  obtain ⟨M, hM⟩ := bound Finset.univ
  exact ⟨M, fun x => hM x (Finset.mem_univ x)⟩

/-- Calls toward the pivot use decreasing sender ranks. Calls away from it
use increasing receiver ranks after every terminal's secret has arrived. -/
theorem pivot_suffices {V A : Type} [Fintype V] {E : Network V A} {T : Set V}
    (h : Pivot E T) : ∃ L, Connects E L T := by
  classical
  obtain ⟨r, I, O, route⟩ := h
  let R : Arcs V := fun x y => support I y x
  obtain ⟨di, hi⟩ := ranks R r
  obtain ⟨do', ho⟩ := ranks (support O) r
  obtain ⟨M, hM⟩ := rank_bound di
  let L : Times V A := fun x y a => if I x y a then M - di x else M + do' y
  refine ⟨L, ?_⟩
  intro s hs t ht
  have rev : ReflTransGen R r s := by
    have flip {x y} (p : ReflTransGen (support I) x y) : ReflTransGen R y x := by
      induction p with
      | refl => exact .refl
      | tail _ he ih => exact .head he ih
    exact flip (route.gather s hs)
  have gather (n : ℕ) : ∀ x, di x < n → ReflTransGen R r x →
      (∀ k, M - di x ≤ k → Knows E L s x k) →
      ∀ k, M ≤ k → Knows E L s r k := by
    induction n with
    | zero => intro x hx; exact False.elim (Nat.not_lt_zero _ hx)
    | succ n ih =>
      intro x hx hp known
      rcases hi x hp with rfl | ⟨y, ⟨a, ha⟩, hy, hlt⟩
      · exact fun k hk => known k (Nat.le_trans (Nat.sub_le _ _) hk)
      · apply ih y (by omega) hy
        intro k hk
        have eq : L x y a = M - di x := ite_eq_left ha
        refine .accept (route.inward x y a ha) ?_ (known _ eq.ge)
        have := hM x
        omega
  have root := gather (di s + 1) s (Nat.lt_succ_self _) rev (fun k _ => .initial k)
  have spread (n : ℕ) : ∀ x, do' x < n → ReflTransGen (support O) r x →
      ∀ k, M + do' x < k → Knows E L s x k := by
    induction n with
    | zero => intro x hx; exact False.elim (Nat.not_lt_zero _ hx)
    | succ n ih =>
      intro x hx hp k hk
      rcases ho x hp with rfl | ⟨y, ⟨a, ha⟩, hy, hlt⟩
      · exact root k (by omega)
      · have eq : L y x a = M + do' x := ite_eq_right (fun hi => route.separate y x a hi ha)
        exact .accept (route.outward y x a ha) (by omega) (ih y (by omega) hy _ (by omega))
  exact paths_iff.mpr ⟨_, spread (do' t + 1) t (Nat.lt_succ_self _) (route.spread t ht)
    (M + do' t + 1) (Nat.lt_succ_self _)⟩

end Calls
end Gossip

#print axioms Gossip.Calls.pivot_suffices
