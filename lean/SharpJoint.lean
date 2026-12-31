import SharpKeep
import SharpSpan

/-! Simultaneous projections of a supplied collection of normalized
complements. All periods and complements are pulled back to the group. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {A B : Set G} {C : Set (Set G)}
variable {H K L S : AddSubgroup G}

def Supplied (A : Set G) (C : Set (Set G)) : Prop :=
  C.Nonempty ∧ C ⊆ codes ⊥ A

def Compatible (A : Set G) (C : Set (Set G)) : Prop :=
  ∃ s, Allowed A s ∧ C ⊆ family A s

def Together (A : Set G) (C : Set (Set G)) (H : AddSubgroup G) : Prop :=
  ∀ B ∈ C, Cover H A (spread H B)

def joint (H : AddSubgroup G) (C : Set (Set G)) : AddSubgroup G where
  carrier := {u | ∀ B ∈ C, u ∈ phase H B}
  zero_mem' := fun B _ => (phase H B).zero_mem
  add_mem' := fun {_x _y} hx hy B h => (phase H B).add_mem (hx B h) (hy B h)
  neg_mem' := fun {_x} hx B h => (phase H B).neg_mem (hx B h)

def FreePath (A : Set G) (C : Set (Set G)) : Prop :=
  ∀ H : AddSubgroup G, phase H A ≤ H → joint H C ≤ H → H = ⊤

def hull (C : Set (Set G)) : AddSubgroup G :=
  AddSubgroup.closure (⋃₀ C)

theorem hull_le : hull C ≤ S ↔ ∀ B ∈ C, B ⊆ S := by
  rw [hull, AddSubgroup.closure_le]
  exact Set.sUnion_subset_iff

theorem mem_hull (hB : B ∈ C) : B ⊆ hull C :=
  hull_le.mp le_rfl B hB

theorem le_joint (H : AddSubgroup G) (C : Set (Set G)) : H ≤ joint H C :=
  fun _ hu B _ => le_phase H B hu

theorem joint_le (hB : B ∈ C) : joint H C ≤ phase H B :=
  fun _ hu => hu B hB

theorem joint_mono (C : Set (Set G)) (hk : H ≤ K) : joint H C ≤ joint K C :=
  fun _ hu B hB => phase_mono B hk (hu B hB)

theorem joint_eq (hk : H ≤ K) (p : K ≤ joint H C) : joint K C = joint H C := by
  apply le_antisymm _ (joint_mono C hk)
  intro x hx B hB
  rw [← phase_eq hk (p.trans (joint_le hB))]
  exact hx B hB

theorem joint_test (hk : H ≤ K) :
    K ≤ joint H C ↔ ∀ B ∈ C, spread H B = spread K B := by
  constructor
  · intro p B hB
    exact (spread_eq hk (p.trans (joint_le hB))).symm
  · intro e x hx B hB
    change x ∈ per (spread H B)
    rw [e B hB]
    exact le_phase K B hx

theorem Supplied.together (h : Supplied A C) : Together A C ⊥ := by
  intro B hB
  have c : Cover ⊥ A B := h.2 hB
  rw [Set.Subset.antisymm (spread_le c.stable) (self_spread _ _)]
  exact c

theorem Together.period (h : Together A C H) (hk : H ≤ K) (p : K ≤ phase H A) :
    Together A C K := by
  intro B hB
  have c := (h B hB).project hk p
  rwa [spread_twice hk] at c

theorem Together.inject (h : Together A C H) (hk : H ≤ K) (p : K ≤ joint H C) :
    Together A C K := by
  intro B hB
  rw [← (joint_test hk).mp p B hB]
  exact (h B hB).enlarge hk (p.trans (joint_le hB))

theorem Together.thin (h : Together A C H) (ne : C.Nonempty) : Thin H (joint H C) A := by
  obtain ⟨B,hB⟩ := ne
  exact (h B hB).thin (joint_le hB)

theorem Together.bound (h : Together A C H) (p : hull C ≤ phase H A) : hull C ≤ H := by
  apply hull_le.mpr
  intro B hB b hb
  have c := h B hB
  have e := c.thin_centres p b (self_spread H B hb) 0 c.zero
    (by rw [sub_zero]; exact mem_hull hB hb)
  rwa [sub_zero] at e

theorem Supplied.fills (h : Supplied A C) : phase (hull C) A = ⊤ := by
  obtain ⟨B,hB⟩ := h.1
  have c : Cover ⊥ A B := h.2 hB
  have all (x : G) : x ∈ spread (hull C) A := by
    obtain ⟨a,ha,hx⟩ := c.covers x
    exact ⟨a,ha,mem_hull hB hx⟩
  exact top_unique fun u _ x => ⟨fun _ => all x,fun _ => all (x+u)⟩

theorem Supplied.nontrivial (h : Supplied A C) (a : A ≠ Set.univ) : ⊥ < hull C := by
  apply lt_of_le_of_ne bot_le
  intro e
  obtain ⟨B,hB⟩ := h.1
  have c : Cover ⊥ A B := h.2 hB
  apply a
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨b,hb,he⟩ := c.covers x
  have hz : x - b ∈ hull C := mem_hull hB he
  rw [← e, AddSubgroup.mem_bot, sub_eq_zero] at hz
  exact hz.symm ▸ hb

theorem Supplied.joint_le_hull (h : Supplied A C) (hs : H ≤ hull C) : joint H C ≤ hull C := by
  obtain ⟨B,hB⟩ := h.1
  have c : Cover ⊥ A B := h.2 hB
  exact (joint_le hB).trans (phase_le_of_subset c.zero (mem_hull hB) hs)


end SharpSeries
