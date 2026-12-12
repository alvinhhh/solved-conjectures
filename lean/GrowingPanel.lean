import GrowingMove
import GrowingCount

/-! From a temporary extra site to a feasible transition with one exchange. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


theorem quota_bound (hk : 0 < k) (n : ℕ) : n ≤ k * liveQuota n k := by
  have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self ((n + k - 1) / k))
  rw [Nat.succ_mul, Nat.mul_comm _ k] at h
  have hq : n ≤ k * quota n k := by unfold quota; omega
  exact hq.trans (Nat.mul_le_mul_left k (le_max_right _ _))

theorem quota_step (hk : 0 < k) (n : ℕ) :
    liveQuota n k ≤ liveQuota (n+1) k ∧ liveQuota (n+1) k ≤ liveQuota n k + 1 := by
  unfold liveQuota quota
  have l : (n+k-1)/k ≤ (n+1+k-1)/k := Nat.div_le_div_right (by omega)
  have u : (n+1+k-1)/k ≤ (n+k-1+k)/k := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hk] at u
  omega

def Viable (B : Balls D M) (k : ℕ) (N C : Finset X) :=
  Legal M k C ∧ ∃ e L U, Ready B N (liveQuota N.card k) e L U ∧
    Service B N (liveQuota N.card k) e L U C

theorem empty_panel (B : Balls D M) (hc : Legal M k C) (hk : 0 < k) :
    Viable B k ∅ C := by
  have one : liveQuota (∅ : Finset X).card k = 1 := by
    simp [liveQuota,quota,Nat.div_eq_of_lt (by omega : k-1 < k)]
  have empty (q : ℕ) : Separate (∅ : Finset X) q ∅ := by
    constructor <;> simp
  have no (G : Finset X) (s : G ⊆ ∅) {q : ℕ} (pos : 0 < q) (c : q ≤ G.card) : False := by
    have := card_le_card s
    simp only [card_empty] at this
    omega
  refine ⟨hc,0,fun _ => ∅,∅,?_⟩
  rw [one]
  refine ⟨⟨⟨by decide,by decide⟩,?_,empty _⟩,?_,?_,?_⟩
  · intro i
    exact ⟨empty _,fun G s c => (no G s (by positivity : 0 < 2^i) c).elim,
      fun G s c => (no G s (by positivity : 0 < 2^i) c).elim⟩
  · exact fun _ _ _ a => (notMem_empty _ a).elim
  · exact fun _ a => (notMem_empty _ a.1).elim
  · exact fun G a => (no G a.1 (by decide : 0 < 1) a.2.1).elim

theorem Viable.arrive (a : Viable B k N C) (hk : 0 < k) (tight : Tight B) (hx : x ∉ N) :
    ∃ E, Viable B k (insert x N) E ∧ Cost C E ≤ 1 := by
  obtain ⟨leg,e,L,U,s,cov⟩ := a
  have step : liveQuota N.card k ≤ liveQuota (insert x N).card k ∧
      liveQuota (insert x N).card k ≤ liveQuota N.card k + 1 := by
    rw [card_insert_of_notMem hx]
    exact quota_step hk _
  obtain ⟨j,V,ok,a,served⟩ := cov.prepare s step.1 step.2
  obtain ⟨L',W,b,d⟩ := a.grow ok served tight x
  let z := B.site {x}
  have mem : ∀ y ∈ insert z C, y ∈ M := by
    intro y hy
    rcases mem_insert.mp hy with rfl|l
    · exact B.mem _
    exact leg.2 y l
  have cost (E : Finset X) (sub : E ⊆ insert z C) : Cost C E ≤ 1 := by
    have few : E \ C ⊆ {z} := by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
      exact mem_singleton.mpr ((mem_insert.mp (sub h1)).resolve_right h2)
    exact (card_le_card few).trans (by simp)
  by_cases m : z ∈ C
  · have size : (insert z C).card = k := by rw [insert_eq_of_mem m,leg.1]
    exact ⟨_,⟨⟨size,mem⟩,j,L',W,b,d⟩,cost _ (Subset.refl _)⟩
  have size : (insert z C).card = k+1 := by rw [card_insert_of_notMem m,leg.1]
  obtain ⟨v,hv,new⟩ := d.removable b (quota_bound hk _) (show k < (insert z C).card by omega)
  have sub := erase_subset v (insert z C)
  refine ⟨_,⟨⟨?_,fun y hy => mem _ (sub hy)⟩,j,L',W,b,new⟩,cost _ sub⟩
  rw [card_erase_of_mem hv,size]
  omega

theorem start_panel (tight : Tight B) (hk : 0 < k) (seed : ∃ C, Legal M k C)
    (N : Finset X) : ∃ C, Viable B k N C := by
  induction N using Finset.induction_on with
  | empty =>
    obtain ⟨C,leg⟩ := seed
    exact ⟨C,empty_panel B leg hk⟩
  | @insert x N hx ih =>
    obtain ⟨C,ok⟩ := ih
    obtain ⟨E,v,_⟩ := ok.arrive hk tight hx
    exact ⟨E,v⟩

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.quota_bound
#print axioms MovingCenters.Incremental.quota_step
#print axioms MovingCenters.Incremental.Viable
#print axioms MovingCenters.Incremental.empty_panel
#print axioms MovingCenters.Incremental.Viable.arrive
#print axioms MovingCenters.Incremental.start_panel
