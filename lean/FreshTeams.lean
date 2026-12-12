import FreshBatch

noncomputable section
open Finset
namespace ThreeCenters.Fresh

abbrev z (b : Bool) (i : ℕ) := Site.side b (.z i)
abbrev fan (b : Bool) (g : Group) := Site.side b (.fan g)
abbrev origin (b : Bool) := Site.side b .goal

def tag : Label → Site
  | none => .pin 0
  | some (b,i) => z b i

def pads (e : ℕ) := (refill e).toFinset
def lift (e : ℕ) (L : Finset Label) := L.image tag ∪ pads e

variable {m e : ℕ} {s s' : Position m} {b : Bool}
def start (m : ℕ) : Position m := ⟨fun _ => 0,none,fun _ => Nat.zero_le _⟩
def team (e : ℕ) (s : Position m) := lift e s.trio
def anchor (s : Position m) (i : Bool) :=
  if s.spare = some i then s.progress i - 1 else s.progress i
def sound (s : Position m) := ∀ i, s.spare = some i → 0 < s.progress i
def plan (s : Position m) (b i : Bool) := if i = b then s.progress i + 1 else s.progress i
def pool (e : ℕ) (s : Position m) (b : Bool) := lift e (s.pool b)

@[simp] theorem tag_inj : Function.Injective tag := by
  rintro (_|⟨b,i⟩) (_|⟨c,j⟩) <;> simp [tag,z]

@[simp] theorem pads_mem {x : Site} :
    x ∈ pads e ↔ ∃ i, 1 ≤ i ∧ i ≤ e ∧ x = .pin i := by simp [pads]

@[simp] theorem pads_card (e : ℕ) : (pads e).card = e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have h : Site.pin (e+1) ∉ pads e := by simp
    rw [show pads (e+1) = insert (.pin (e+1)) (pads e) by simp [pads,refill],
      card_insert_of_notMem h,ih]

theorem lift_card (e : ℕ) (L : Finset Label) : (lift e L).card = e + L.card := by
  have h : Disjoint (L.image tag) (pads e) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,_,eq⟩ := pads_mem.mp h
    cases y with
    | none => simp [tag] at eq; omega
    | some a => cases a; simp [tag,z] at eq
  rw [lift,card_union_of_disjoint h,card_image_of_injective _ tag_inj,pads_card,Nat.add_comm]

theorem team_filled (s : Position m) (e : ℕ) : filled e (team e s) := by
  intro i hi h
  exact mem_union_right _ (pads_mem.mpr ⟨i,hi,h,rfl⟩)

theorem is_current (s : Position m) (e : ℕ) (i : Bool) :
    z i (s.progress i) ∈ team e s := by
  apply mem_union_left
  apply mem_image.mpr
  exact ⟨s.current i,by cases i <;> simp [Position.trio],rfl⟩

theorem is_anchor (s : Position m) (e : ℕ) (i : Bool) :
    z i (anchor s i) ∈ team e s := by
  unfold anchor
  split
  · next h =>
    apply mem_union_left
    apply mem_image.mpr
    exact ⟨s.extra,by simp [Position.trio],by simp [Position.extra,h,tag]⟩
  · exact is_current s e i

theorem anchor_le (s : Position m) (i : Bool) : anchor s i ≤ s.progress i := by
  unfold anchor; split <;> omega

theorem team_local {i : Bool} {x : Node} (h : Site.side i x ∈ team e s) :
    x = .z (s.progress i) ∨ x = .z (anchor s i) := by
  rcases mem_union.mp h with h|h
  · obtain ⟨l,hl,eq⟩ := mem_image.mp h
    simp only [Position.trio,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · cases hs : s.spare with
      | none => simp [Position.extra,hs,tag] at eq
      | some a =>
        simp [Position.extra,hs,tag,z] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact .inr (by simp [anchor,hs])
    all_goals
      simp [Position.current,tag,z] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .inl rfl
  · simp at h

theorem pool_eq (e : ℕ) (s : Position m) (b : Bool) :
    pool e s b = insert (z b (s.progress b + 1)) (team e s) := by
  rw [pool, Position.pool_eq, lift, image_insert, insert_union]
  rfl

theorem pool_main (e : ℕ) (s : Position m) (b i : Bool) :
    z i (plan s b i) ∈ pool e s b := by
  rw [pool_eq]
  by_cases h : i = b
  · subst i; simp [plan]
  · exact mem_insert_of_mem (by simpa [plan,h] using is_current s e i)

theorem anchor_ready (hr : s.ready b) : anchor s b = s.progress b :=
  ite_eq_right hr

theorem plan_bounds (r : s.ready b) (h : s.progress b < m) (i : Bool) :
    anchor s i ≤ plan s b i ∧ plan s b i ≤ anchor s i + 1 ∧ plan s b i ≤ m := by
  by_cases hi : i = b
  · subst i; simp [plan,anchor_ready r]; omega
  have hi' := s.bound i
  simp only [plan,hi,ite_false,anchor]
  split <;> omega

theorem pool_local (r : s.ready b) {i : Bool} {x : Node} (h : Site.side i x ∈ pool e s b) :
    x = .z (plan s b i) ∨ x = .z (anchor s i) := by
  rw [pool_eq] at h
  rcases mem_insert.mp h with h|h
  · simp only [z,Site.side.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .inl (by simp [plan])
  rcases team_local h with rfl|rfl
  · by_cases hi : i = b
    · subst i; exact .inr (by rw [anchor_ready r])
    · exact .inl (by simp [plan,hi])
  · exact .inr rfl

theorem step_data (hs : sound s) (h : s.step s' b) :
    sound s' ∧ s'.turn = s.turn+1 ∧
    (∀ i, s'.progress i = plan s b i) ∧ (∀ i, anchor s i ≤ anchor s' i) := by
  obtain ⟨hr, ha, hb, hv⟩ := h
  have eq (i : Bool) : s'.progress i = plan s b i := by
    by_cases hi : i = b
    · subst i; simpa [plan] using ha
    · have hne : i = (!b) := by cases i <;> cases b <;> simp_all
      rw [hne]; simpa [plan] using hb
  refine ⟨?_,?_,eq,?_⟩
  · intro i hi
    rw [eq, plan]
    split
    · omega
    · next hne => exact hs i (by rcases hv with a|a <;> simp_all)
  · unfold Position.turn
    rw [eq,eq]; cases b <;> simp [plan] <;> omega
  · intro i
    by_cases hi : i = b
    · subst i; rw [anchor_ready hr,anchor,ha]; split <;> omega
    rw [anchor,anchor,eq,plan,ite_eq_right hi]
    rcases hv with a|a
    · rw [a]
    · rw [a]; simp [Ne.symm hi]; split <;> omega

theorem project {D : Panel} (r : s.ready b) (h : s.progress b < m)
    (size : D.card = e+3) (sub : D ⊆ pool e s b) (hp : pads e ⊆ D)
    (main : ∀ i, z i (plan s b i) ∈ D) :
    ∃ s', s.step s' b ∧ team e s' = D := by
  let L := (s.pool b).filter (fun y => tag y ∈ D)
  have hd : lift e L = D := by
    ext x
    rw [lift,mem_union,mem_image]
    constructor
    · rintro (⟨y,hy,rfl⟩|h')
      · exact (mem_filter.mp hy).2
      · exact hp h'
    · intro hx
      rcases mem_union.mp (sub hx) with h'|h'
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
        exact .inl ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
      · exact .inr h'
  have sz : L.card = 3 := by rw [← hd,lift_card] at size; omega
  have keep : s.front b ⊆ L := by
    intro y hy
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hy),?_⟩
    simp only [Position.front,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · simpa [plan,tag] using main b
    · simpa [Position.current,plan,tag] using main (!b)
  obtain ⟨s',hs,he⟩ := s.project b h r sz (filter_subset _ _) keep
  exact ⟨s',hs,by rw [team,he,hd]⟩

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.z
#print axioms ThreeCenters.Fresh.fan
#print axioms ThreeCenters.Fresh.origin
#print axioms ThreeCenters.Fresh.tag
#print axioms ThreeCenters.Fresh.pads
#print axioms ThreeCenters.Fresh.lift
#print axioms ThreeCenters.Fresh.start
#print axioms ThreeCenters.Fresh.team
#print axioms ThreeCenters.Fresh.anchor
#print axioms ThreeCenters.Fresh.sound
#print axioms ThreeCenters.Fresh.plan
#print axioms ThreeCenters.Fresh.pool
#print axioms ThreeCenters.Fresh.tag_inj
#print axioms ThreeCenters.Fresh.pads_mem
#print axioms ThreeCenters.Fresh.pads_card
#print axioms ThreeCenters.Fresh.lift_card
#print axioms ThreeCenters.Fresh.team_filled
#print axioms ThreeCenters.Fresh.is_current
#print axioms ThreeCenters.Fresh.is_anchor
#print axioms ThreeCenters.Fresh.anchor_le
#print axioms ThreeCenters.Fresh.team_local
#print axioms ThreeCenters.Fresh.pool_eq
#print axioms ThreeCenters.Fresh.pool_main
#print axioms ThreeCenters.Fresh.anchor_ready
#print axioms ThreeCenters.Fresh.plan_bounds
#print axioms ThreeCenters.Fresh.pool_local
#print axioms ThreeCenters.Fresh.step_data
#print axioms ThreeCenters.Fresh.project
