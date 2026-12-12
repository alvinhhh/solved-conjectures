import GrowingPanel
import GrowingTight
import OnlineFairness

/-! Exact feasibility and a policy using the old population and panel and the new population for all insertion streams. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


def Arrival (N E : Finset X) : Prop := ∃ x, x ∉ N ∧ E = insert x N

def Guarantee (D : Dist X) (M : Set X) (k : ℕ) (r : ℝ) (N C : Finset X) :=
  ∀ G : Finset X, G ⊆ N → G.Nonempty → quota N.card k ≤ G.card →
    ∀ y ∈ M, ∃ i ∈ G, ∃ c ∈ C, D.d i c ≤ r * D.d i y

/-- Any initial population is permitted. One new voter identity may be
added per step. Repeating a population uses no exchange. -/
def Success (D : Dist X) (M : Set X) (k : ℕ) (r : ℝ) (P : Policy X) :=
  ∀ N : ℕ → Finset X, (∀ t, N t = N (t+1) ∨ Arrival (N t) (N (t+1))) →
    ∀ t, Legal M k (P.run N t) ∧ Guarantee D M k r (N t) (P.run N t) ∧
      Cost (P.run N t) (P.run N (t+1)) ≤ 1 ∧
      (N t = N (t+1) → P.run N t = P.run N (t+1))

theorem Viable.guarantee (a : Viable B k N C) (tight : Tight B) :
    Guarantee D M k 126 N C := by
  intro G sub ne size y hy
  obtain ⟨_,_,_,_,s,w⟩ := a
  exact w.fair s tight sub (max_le (card_pos.mpr ne) size) hy

theorem policy (hk : 0 < k) (seed : ∃ C, Legal M k C) (hmin : ZeroAttained D M) :
    ∃ P, Success D M k 126 P := by
  have hm : M.Nonempty := by
    obtain ⟨C,leg⟩ := seed
    obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_eq leg.1.symm)
    exact ⟨x,leg.2 x hx⟩
  obtain ⟨B,tight⟩ := tight_balls hmin hm
  have select : ∀ N C E : Finset X, ∃ C', (N = E → C = C') ∧
      (Viable B k N C → (N = E ∨ Arrival N E) → Viable B k E C' ∧ Cost C C' ≤ 1) := by
    intro N C E
    by_cases he : N = E
    · subst E
      exact ⟨C,fun _ => rfl,fun h _ => ⟨h,by simp [Cost]⟩⟩
    by_cases h : Viable B k N C ∧ Arrival N E
    · obtain ⟨v,x,hx,rfl⟩ := h
      obtain ⟨C',next,cost⟩ := v.arrive hk tight hx
      exact ⟨C',fun e => (he e).elim,fun _ _ => ⟨next,cost⟩⟩
    exact ⟨C,fun _ => rfl,fun hl hu => (h ⟨hl,hu.resolve_left he⟩).elim⟩
  let P : Policy X := ⟨fun N => Classical.choose (start_panel tight hk seed N),
    fun N C E => Classical.choose (select N C E)⟩
  refine ⟨P,?_⟩
  intro N steps
  have step (t : ℕ) (v : Viable B k (N t) (P.run N t)) :
      Viable B k (N (t+1)) (P.run N (t+1)) ∧ Cost (P.run N t) (P.run N (t+1)) ≤ 1 := by
    rw [Policy.run]
    exact (Classical.choose_spec (select (N t) (P.run N t) (N (t+1)))).2 v (steps t)
  have live : ∀ t, Viable B k (N t) (P.run N t) := by
    intro t
    induction t with
    | zero => exact Classical.choose_spec (start_panel tight hk seed (N 0))
    | succ t ih => exact (step t ih).1
  intro t
  refine ⟨(live t).1,(live t).guarantee tight,(step t (live t)).2,?_⟩
  rw [Policy.run]
  exact (Classical.choose_spec (select (N t) (P.run N t) (N (t+1)))).1

theorem necessary (hk : 0 < k) {P : Policy X} {r : ℝ} (hr : 0 < r)
    (a : Success D M k r P) : (∃ C, Legal M k C) ∧ ZeroAttained D M := by
  refine ⟨⟨_,(a (fun _ => ∅) (fun _ => Or.inl rfl) 0).1⟩,singleton_necessity ?_⟩
  intro x
  let N : ℕ → Finset X := fun _ => {x}
  obtain ⟨hc,hf,_⟩ := a N (fun _ => Or.inl rfl) 0
  have hn : (P.run N 0).Nonempty := card_pos.mp (by rw [hc.1]; exact hk)
  refine ⟨P.run N 0,hn,hc.2,r,hr,?_⟩
  intro y hy
  have hq : quota (N 0).card k ≤ ({x} : Finset X).card := by
    change quota ({x} : Finset X).card k ≤ _
    rw [card_singleton,quota,show 1 + k - 1 = k by omega,Nat.div_self hk]
  obtain ⟨i,hi,c,hc',d⟩ := hf {x} (Subset.refl _) (singleton_nonempty _) hq y hy
  rw [mem_singleton.mp hi] at d
  exact ⟨c,hc',d⟩

theorem insertion_criterion (hk : 0 < k) :
    (∃ r : ℝ, 0 < r ∧ ∃ P, Success D M k r P) ↔ (∃ C, Legal M k C) ∧ ZeroAttained D M := by
  constructor
  · rintro ⟨_,hr,_,a⟩
    exact necessary hk hr a
  rintro ⟨seed,z⟩
  exact ⟨126,by norm_num,policy hk seed z⟩

theorem finite_policy (D : Dist X) (M : Finset X) (hk : 0 < k) (hm : k ≤ M.card) :
    ∃ P, Success D (↑M : Set X) k 126 P := by
  obtain ⟨C,sub,count⟩ := exists_subset_card_eq hm
  exact policy hk ⟨C,count,fun _ hi => sub hi⟩ (finite_attains D M (card_pos.mp (hk.trans_le hm))).zero

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.Arrival
#print axioms MovingCenters.Incremental.Guarantee
#print axioms MovingCenters.Incremental.Success
#print axioms MovingCenters.Incremental.Viable.guarantee
#print axioms MovingCenters.Incremental.policy
#print axioms MovingCenters.Incremental.necessary
#print axioms MovingCenters.Incremental.insertion_criterion
#print axioms MovingCenters.Incremental.finite_policy
