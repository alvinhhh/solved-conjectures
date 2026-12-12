import GrowingService

/-! Raising the quota and updating all layers before deleting a redundant site. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


variable {L L' : Layers X}

/-- Remove unserved bases only after moving into the appropriate epoch. -/
theorem Service.prepare (a : Service B N h e L U C) (s : Ready B N h e L U)
    (low : h ≤ q) (high : q ≤ h+1) :
    ∃ j V, Ready B N q j L V ∧ Service B N q j L V C ∧
      ∀ T ∈ V, Within B C T (77/5) := by
  rcases s.epoch.raise low high with ep|ep
  · let V := U.filter (fun T => Within B C T (77/5))
    refine ⟨e,V,⟨ep,s.layer,s.base.shrink (filter_subset _ _)⟩,⟨a.large,a.middle,?_⟩,
      fun _ ht => (mem_filter.mp ht).2⟩
    rintro G ⟨sub,size,sp⟩
    obtain ⟨P,hp,p,w⟩ := a.small G ⟨sub,low.trans size,sp⟩
    exact ⟨P,mem_filter.mpr ⟨hp,w⟩,p,w⟩
  refine ⟨e+1,L (e+1),⟨ep,s.layer,(s.layer _).pack⟩,?_,fun _ ht => a.middle_bound ht⟩
  refine ⟨fun i hi => a.large i (by omega),fun T ht => a.large (e+2) le_rfl T ht.1,?_⟩
  rintro G ⟨sub,size,sp⟩
  obtain ⟨T,ht,p⟩ := (s.layer (e+1)).small G sub (ep.low.trans size) sp
  exact ⟨T,ht,p,a.middle_bound ht⟩

theorem Middle.previous (a : Middle B L' e T) (ht : T ∈ L (e+1))
    (moves : ∀ i, Update B N x (2^i) (L i) (L' i)) : Middle B L e T := by
  refine ⟨ht,?_⟩
  intro i hi P hp
  rcases (moves i).stay _ hp with h|⟨Q,hq,d⟩
  · exact a.2 _ hi _ h
  exact (a.2 _ hi _ hq).trans_le (d.closer (B.site T) le_rfl)

theorem singleton_covers (tight : Tight B) (hit : x ∈ T) (C : Finset X) :
    Within B (insert (B.site {x}) C) T 11 := by
  have r := tight {x} (singleton_nonempty _) (B.site T) (B.mem T) _ (B.nonneg T)
    (by simpa using B.bound T x hit)
  have m : Meets T {x} := ⟨x,hit,mem_singleton_self _⟩
  exact ⟨_,mem_insert_self _ _,by linarith only [m.distance B,r,B.nonneg T]⟩

theorem Service.grow (a : Service B N h e L U C) (s : Ready B N h e L U)
    (bases : ∀ T ∈ U, Within B C T (77/5)) (tight : Tight B) (x : X) :
    ∃ L' V, Ready B (insert x N) h e L' V ∧
      Service B (insert x N) h e L' V (insert (B.site {x}) C) := by
  choose L' lays moves using fun i => (s.layer i).advance (by positivity) x
  obtain ⟨V,pack,m⟩ := s.base.update B s.epoch.low x
  have small : CoverSmall B N (2^e) h U := by
    intro G sub size sp
    obtain ⟨P,hp,p,_⟩ := a.small _ ⟨sub,size,sp⟩
    exact ⟨P,hp,p⟩
  refine ⟨L',V,⟨s.epoch,lays,pack⟩,?_,?_,?_⟩
  · intro i hi T ht
    rcases (moves i).new _ ht with h|hit
    · exact (a.large _ hi _ h).weaken (subset_insert _ _) le_rfl
    exact singleton_covers tight hit C
  · intro T ht
    rcases (moves (e+1)).new _ ht.1 with h|hit
    · exact (a.middle _ (ht.previous h moves)).weaken (subset_insert _ _) le_rfl
    exact singleton_covers tight hit C
  · rintro G ⟨sub,size,sp⟩
    obtain ⟨P,hp,p⟩ := m.small pack s.epoch.low s.epoch.pos small G sub size sp
    refine ⟨P,hp,p,?_⟩
    rcases m.new _ hp with h|hit
    · exact (bases _ h).weaken (subset_insert _ _) le_rfl
    exact (singleton_covers tight hit C).weaken (Subset.refl _) (by norm_num)

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.Service.prepare
#print axioms MovingCenters.Incremental.Middle.previous
#print axioms MovingCenters.Incremental.singleton_covers
#print axioms MovingCenters.Incremental.Service.grow
