import GrowingPack

/-! At an epoch boundary the former middle layer supplies all bases.
Higher layers can suppress a middle requirement only when the implied
service remains valid through every future replacement. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


abbrev Layers (X : Type*) := ℕ → Finset (Finset X)

variable {L L' : Layers X}

structure Epoch (h e : ℕ) : Prop where
  low : 2^e ≤ h
  high : h < 2^(e+1)

theorem Epoch.pos (a : Epoch h e) : 0 < h := lt_of_lt_of_le (by positivity) a.low

theorem Epoch.raise (a : Epoch h e) (lo : h ≤ q) (hi : q ≤ h+1) :
    Epoch q e ∨ Epoch q (e+1) := by
  rcases lt_or_ge q (2^(e+1)) with l|l
  · exact Or.inl ⟨a.low.trans lo,l⟩
  have x := a.high
  have y : 0 < 2^(e+1) := by positivity
  exact Or.inr ⟨l,by rw [pow_succ]; omega⟩

structure Ready (B : Balls D M) (N : Finset X) (h e : ℕ) (L : Layers X)
    (U : Finset (Finset X)) : Prop where
  epoch : Epoch h e
  layer : ∀ i, Layer B N (2^i) (L i)
  base : Separate N (2^e) U

def Middle (B : Balls D M) (L : Layers X) (e : ℕ) (T : Finset X) :=
  T ∈ L (e+1) ∧
    ∀ i, e+2 ≤ i → ∀ P ∈ L i,
      77/5 * B.radius T < D.d (B.site T) (B.site P) + 11 * B.radius P

def Light (B : Balls D M) (N : Finset X) (h e : ℕ) (G : Finset X) :=
  G ⊆ N ∧ h ≤ G.card ∧ Sparse B N (2^e) G

structure Service (B : Balls D M) (N : Finset X) (h e : ℕ) (L : Layers X)
    (U : Finset (Finset X)) (C : Finset X) : Prop where
  large : ∀ i, e+2 ≤ i → ∀ T ∈ L i, Within B C T 11
  middle : ∀ T, Middle B L e T → Within B C T 11
  small : ∀ G, Light B N h e G → ∃ P ∈ U, Proxy B G P ∧ Within B C P (77/5)

theorem Within.weaken {a t : ℝ} (cov : Within B C T a) (sub : C ⊆ E) (le : a ≤ t) :
    Within B E T t := by
  obtain ⟨c,hc,dc⟩ := cov
  exact ⟨c,sub hc,dc.trans (mul_le_mul_of_nonneg_right le (B.nonneg T))⟩

theorem Service.middle_bound (a : Service B N h e L U C) (ht : T ∈ L (e+1)) :
    Within B C T (77/5) := by
  by_cases act : Middle B L e T
  · exact (a.middle T act).weaken (Subset.refl _) (by norm_num)
  unfold Middle at act
  push Not at act
  obtain ⟨i,hi,P,hp,g⟩ := act ht
  obtain ⟨c,hc,dc⟩ := a.large i hi P hp
  exact ⟨c,hc,by linarith only [D.tri (B.site T) (B.site P) c,dc,g]⟩

theorem Service.group (a : Service B N h e L U C) (setup : Ready B N h e L U)
    (tight : Tight B) (sub : G ⊆ N) (size : h ≤ G.card) :
    Within B C G (245/2) := by
  by_cases sp : Sparse B N (2^e) G
  · obtain ⟨P,_,pg,c,hc,dc⟩ := a.small G ⟨sub,size,sp⟩
    refine ⟨c,hc,?_⟩
    linarith only [D.tri (B.site G) (B.site P) c,pg.meet.distance B,pg.rad,dc,B.nonneg G]
  unfold Sparse at sp
  push Not at sp
  obtain ⟨A,ha,ca,bd,_⟩ := sp
  have count : 2^(e+1) ≤ A.card := by rwa [pow_succ,Nat.mul_comm]
  obtain ⟨T,ht,x,hx,d⟩ := (setup.layer (e+1)).reach _ ha count
  have small := tight A ⟨x,hx⟩ (B.site G) (B.mem G) (27/5 * B.radius G) (by
    have := B.nonneg G
    positivity) bd
  obtain ⟨c,hc,dc⟩ := a.middle_bound ht
  refine ⟨c,hc,?_⟩
  linarith only [d,dc,small,bd x hx,D.tri (B.site G) x (B.site T),D.tri (B.site G) (B.site T) c,
    B.nonneg G]

theorem Service.fair (a : Service B N h e L U C) (setup : Ready B N h e L U)
    (tight : Tight B) (sub : G ⊆ N) (size : h ≤ G.card) (mem : z ∈ M) :
    ∃ i ∈ G, ∃ c ∈ C, D.d i c ≤ 126 * D.d i z := by
  have ne := card_pos.mp (setup.epoch.pos.trans_le size)
  obtain ⟨i,hi,far⟩ := G.exists_max_image (D.d z) ne
  have r := tight G ne z mem _ (D.nonneg z i) far
  obtain ⟨c,hc,d⟩ := a.group setup tight sub size
  refine ⟨i,hi,c,hc,?_⟩
  linarith only [D.tri i (B.site G) c,D.symm i (B.site G),B.bound G i hi,r,d,
    D.symm i z,D.nonneg i z]

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.Layers
#print axioms MovingCenters.Incremental.Epoch
#print axioms MovingCenters.Incremental.Epoch.pos
#print axioms MovingCenters.Incremental.Epoch.raise
#print axioms MovingCenters.Incremental.Ready
#print axioms MovingCenters.Incremental.Middle
#print axioms MovingCenters.Incremental.Light
#print axioms MovingCenters.Incremental.Service
#print axioms MovingCenters.Incremental.Within.weaken
#print axioms MovingCenters.Incremental.Service.middle_bound
#print axioms MovingCenters.Incremental.Service.group
#print axioms MovingCenters.Incremental.Service.fair
