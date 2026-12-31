import SharpBridges

/-! Membership of a complement in a series family is detected by equality
of two projections at each injection. These tests persist under exchange. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {L H K T : AddSubgroup G} {B : Set G}

def Keeps (B : Set G) (H : AddSubgroup G) : Tail G → Prop
  | [] => True
  | (K,L)::t => spread H B = spread K B ∧ Keeps B L t

def Expands (L : AddSubgroup G) (t : Tail G) (T : AddSubgroup G) (w : Tail G) : Prop :=
  ∀ B : Set G, Keeps B L t → Keeps B T w

def family (A : Set G) (s : Series G) : Set (Set G) :=
  {B | Cover ⊥ A B ∧ Keeps B s.1 s.2}

theorem spread_sup (K T : AddSubgroup G) (B : Set G) :
    spread T (spread K B) = spread (K ⊔ T) B := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,⟨b,hb,hk⟩,ht⟩
    exact ⟨b,hb,AddSubgroup.mem_sup.mpr ⟨y-b,hk,x-y,ht,by abel⟩⟩
  · rintro x ⟨b,hb,e⟩
    obtain ⟨k,hk,t,ht,he⟩ := AddSubgroup.mem_sup.mp e
    refine ⟨b+k,⟨b,hb,by rwa [add_sub_cancel_left]⟩,?_⟩
    rw [show x-(b+k)=x-b-k by abel,←he,add_sub_cancel_left]
    exact ht

theorem swap_test (lt : L ≤ T) (e : spread L B = spread K B) :
    spread T B = spread (K ⊔ T) B := by
  rw [← spread_sup,← e,spread_twice lt]

theorem split_test (lh : L ≤ H) (hk : H ≤ K) (e : spread L B = spread K B) :
    spread L B = spread H B ∧ spread H B = spread K B := by
  have f := swap_test lh e
  rw [sup_eq_left.mpr hk] at f
  exact ⟨e.trans f.symm,f⟩


end SharpSeries
