import SharpFamilies

/-! Lifting across a subgroup of periods means choosing one small coset
inside each occupied large coset, with the identity coset fixed. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {K L : AddSubgroup G} {A B D : Set G}

structure Choice (K L : AddSubgroup G) (B D : Set G) : Prop where
  zero : (0 : G) ∈ B
  stable : K ≤ per B
  thin : Thin K L B
  image : spread L B = D

theorem Cover.thin_centres (h : Cover K A B) (p : L ≤ phase K A) :
    Thin K L B := by
  intro c hc d hd e
  obtain ⟨a,ha,_⟩ := h.covers 0
  obtain ⟨b,hb,hb'⟩ := absorb p ha e
  have mem : a + c - b ∈ B := by
    apply move_mem h.stable hd
    rwa [show a + c - b - d = a + (c - d) - b by abel]
  have r := h.unique (a + c) a ha b hb (by rwa [add_sub_cancel_left]) mem
  have u := K.sub_mem hb' r
  rwa [show a + (c - d) - b - (a - b) = c - d by abel] at u

theorem reduce_centre (kl : K ≤ L) (s : K ≤ per B) (p : L ≤ phase K A) {a x : G}
    (ha : a ∈ A) (hx : x - a ∈ spread L B) :
    ∃ b ∈ A, x - b ∈ B ∧ a - b ∈ L := by
  obtain ⟨c,hc,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := absorb p ha he
  have e : x - b - c ∈ K := by
    rwa [show x - b - c = a + (x - a - c) - b by abel]
  refine ⟨b,hb,move_mem s hc e,?_⟩
  rw [show a - b = (x - b - c) - (x - a - c) by abel]
  exact L.sub_mem (kl e) he

theorem Cover.project (h : Cover K A B) (kl : K ≤ L) (p : L ≤ phase K A) :
    Cover L A (spread L B) := by
  refine ⟨self_spread L B h.zero, le_phase L B, ?_, ?_⟩
  · intro x
    obtain ⟨a,ha,he⟩ := h.covers x
    exact ⟨a,ha,self_spread L B he⟩
  · intro x a ha b hb ea eb
    obtain ⟨c,hc,ec,ac⟩ := reduce_centre kl h.stable p ha ea
    obtain ⟨d,hd,ed,bd⟩ := reduce_centre kl h.stable p hb eb
    have cd := kl (h.unique x c hc d hd ec ed)
    rw [show a - b = a - c + (c - d) - (b - d) by abel]
    exact L.sub_mem (L.add_mem ac cd) bd

theorem Cover.section (h : Cover K A B) (p : L ≤ phase K A) :
    Choice K L B (spread L B) :=
  ⟨h.zero,h.stable,h.thin_centres p,rfl⟩

theorem Choice.subset (s : Choice K L B D) : B ⊆ D := by
  rw [← s.image]
  exact self_spread L B

theorem Choice.lift (s : Choice K L B D) (h : Cover L A D)
    (kl : K ≤ L) (p : L ≤ phase K A) : Cover K A B := by
  refine ⟨s.zero,s.stable,?_,?_⟩
  · intro x
    obtain ⟨a,ha,he⟩ := h.covers x
    rw [← s.image] at he
    obtain ⟨b,hb,hx,_⟩ := reduce_centre kl s.stable p ha he
    exact ⟨b,hb,hx⟩
  · intro x a ha b hb ea eb
    have u := h.unique x a ha b hb (s.subset ea) (s.subset eb)
    rw [show a - b = (x - b) - (x - a) by abel] at u ⊢
    exact s.thin _ eb _ ea u


end SharpSeries
