import InverseTree
import InverseGeometry

/-! From finite trees to profiles and back. -/

section
/-! Mass balance between levels is the only obstruction to assigning children. -/
namespace TreeIndex.Profile
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {P : Profile V} {s : ℕ → V} {p : V → V}

private theorem fiber_eq (hp : P.Route s p) {x : V} {j k : ℕ}
    (hx : x ∈ P.cell j k) :
    ((P.cell j (k+1)).filter fun y => p y = x) =
      (univ.filter fun y => P.t y ≠ 0 ∧ p y = x) := by
  obtain ⟨hix, htx⟩ := (mem_filter.mp hx).2
  ext y
  simp only [cell, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, hky⟩, hxy⟩
    exact ⟨by omega, hxy⟩
  · rintro ⟨hy, hxy⟩
    obtain ⟨hi, ht⟩ := hp.branch y hy
    rw [hxy] at hi ht
    exact ⟨⟨by omega, by omega⟩, hxy⟩

theorem balanced_of_route (hp : P.Route s p) (hc : P.Counts p) : P.Balanced := by
  intro j k
  have hmap : Set.MapsTo p (P.cell j (k+1) : Set V) (P.cell j k : Set V) := by
    intro y hy
    obtain ⟨hi, ht⟩ := (mem_filter.mp hy).2
    obtain ⟨hi', ht'⟩ := hp.branch y (by omega)
    exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro x hx
  rw [fiber_eq hp hx, hc]

theorem balanced_iff_route (P : Profile V) (s : ℕ → V) :
    P.Balanced ↔ ∃ p : V → V, P.Route s p ∧ P.Counts p := by
  constructor
  · intro h
    have aux := fun j k => allocate (P.cell j k) (P.cell j (k+1)) P.c (h j k)
    choose f hmem hsize using aux
    let p (y : V) := if P.t y = 0 then s (P.i y - 1) else f (P.i y) (P.t y - 1) y
    have hp : P.Route s p := by
      constructor
      · intro y hzero
        exact ite_eq_left hzero
      · intro y hy
        have hy' : y ∈ P.cell (P.i y) (P.t y-1+1) := by
          exact mem_filter.mpr ⟨mem_univ _, rfl, by omega⟩
        obtain ⟨hi, ht⟩ := (mem_filter.mp (hmem _ _ y hy')).2
        simp only [p, ite_eq_right hy]
        exact ⟨hi, by omega⟩
    refine ⟨p, hp, ?_⟩
    intro x
    have hx : x ∈ P.cell (P.i x) (P.t x) := mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
    rw [← fiber_eq hp hx, ← hsize _ _ x hx]
    apply congrArg Finset.card
    apply filter_congr
    intro y hy
    obtain ⟨hi, ht⟩ := (mem_filter.mp hy).2
    simp [p, hi, ht]
  · rintro ⟨_, hp, hc⟩
    exact balanced_of_route hp hc

end TreeIndex.Profile
end

section
/-! Distances from the endpoints of the distinguished path in a profile realization. -/

namespace TreeIndex.Profile
open SimpleGraph

variable {V : Type*} {P : Profile V} {s : ℕ → V} {p : V → V}
    (hs : P.Shape s) (hp : P.Route s p)

include hs in
theorem left_zero : P.left (s 0) = 0 := by
  obtain ⟨hi, ht⟩ := hs.base 0 (Nat.zero_le _)
  simp [left, hi, ht]

include hs hp

theorem route_root : p (s 0) = s 0 := by
  obtain ⟨hi, ht⟩ := hs.base 0 (Nat.zero_le _)
  rw [hp.path _ ht, hi, Nat.zero_sub]

theorem route_step (x : V) (hx : x ≠ s 0) : P.left (p x) + 1 = P.left x := by
  unfold left
  by_cases ht : P.t x = 0
  · have hu := hs.unique x ht
    have hi : P.i x ≠ 0 := fun h => hx (hu.trans (congrArg s h))
    have := hs.bounds x
    obtain ⟨hi', ht'⟩ := hs.base (P.i x - 1) (by omega)
    rw [hp.path _ ht, hi', ht']
    omega
  · obtain ⟨hi, ht'⟩ := hp.branch x ht
    omega

theorem route_isTree [Fintype V] : (parentGraph p).IsTree :=
  parentGraph_isTree p (s 0) P.left (left_zero hs) (route_root hs hp) (route_step hs hp)

/-- Rerooting at the right endpoint only reverses edges on the distinguished path. -/
private def toRight (P : Profile V) (s : ℕ → V) (p : V → V) (x : V) : V :=
  if P.t x = 0 then s (min (P.i x + 1) P.D) else p x

private theorem toRight_graph : parentGraph p = parentGraph (toRight P s p) := by
  have forward (x : V) (hne : x ≠ p x) :
      toRight P s p x = p x ∨ toRight P s p (p x) = x := by
    by_cases ht : P.t x = 0
    · right
      have hu := hs.unique x ht
      have hb := hs.bounds x
      have hi : P.i x ≠ 0 := by
        intro h
        apply hne
        rw [hp.path _ ht, h, Nat.zero_sub]
        exact hu.trans (congrArg s h)
      obtain ⟨hi', ht'⟩ := hs.base (P.i x - 1) (by omega)
      rw [hp.path _ ht, toRight, ite_eq_left ht', hi', show min (P.i x - 1 + 1) P.D = P.i x by omega]
      exact hu.symm
    · exact Or.inl (ite_eq_right ht)
  have backward (x : V) (hne : x ≠ toRight P s p x) :
      p x = toRight P s p x ∨ p (toRight P s p x) = x := by
    by_cases ht : P.t x = 0
    · right
      have hu := hs.unique x ht
      have hb := hs.bounds x
      have hi : P.i x ≠ P.D := by
        intro h
        apply hne
        rw [toRight, ite_eq_left ht, min_eq_right (by omega)]
        exact hu.trans (congrArg s h)
      obtain ⟨hi', ht'⟩ := hs.base (P.i x + 1) (by omega)
      rw [toRight, ite_eq_left ht, min_eq_left (by omega), hp.path _ ht', hi', Nat.add_sub_cancel]
      exact hu.symm
    · exact Or.inl (ite_eq_right ht).symm
  ext u v
  rw [parentGraph_adj, parentGraph_adj]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨hne, forward _ hne⟩
    · exact ⟨hne, (forward _ hne.symm).symm⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨hne, backward _ hne⟩
    · exact ⟨hne, (backward _ hne.symm).symm⟩

theorem route_distances (x : V) :
    (parentGraph p).dist (s 0) x = P.left x ∧
    (parentGraph p).dist (s P.D) x = P.right x := by
  refine ⟨parentGraph_dist p (s 0) P.left (left_zero hs) (route_root hs hp) (route_step hs hp) x, ?_⟩
  rw [toRight_graph hs hp]
  obtain ⟨hD, htD⟩ := hs.base P.D le_rfl
  refine parentGraph_dist _ _ P.right ?_ ?_ ?_ x
  · simp [right, hD, htD]
  · rw [toRight, ite_eq_left htD, hD, min_eq_right (by omega)]
  · intro y hy
    unfold right
    by_cases ht : P.t y = 0
    · have hu := hs.unique y ht
      have hi : P.i y ≠ P.D := fun h => hy (hu.trans (congrArg s h))
      have := hs.bounds y
      obtain ⟨hi', ht'⟩ := hs.base (P.i y + 1) (by omega)
      rw [toRight, ite_eq_left ht, min_eq_left (by omega), hi', ht']
      omega
    · obtain ⟨hi, ht'⟩ := hp.branch y ht
      rw [toRight, ite_eq_right ht, hi]
      omega

theorem route_diameter [Fintype V] (x y : V) :
    (parentGraph p).dist x y ≤ (parentGraph p).dist (s 0) (s P.D) := by
  have h := four_point (route_isTree hs hp) (s 0) (s P.D) x y
  obtain ⟨hlx, hrx⟩ := route_distances hs hp x
  obtain ⟨hly, hry⟩ := route_distances hs hp y
  have hd := (route_distances hs hp (s P.D)).1
  rw [hd, hlx, hrx, hly, hry] at h
  rw [hd]
  unfold left right at *
  have := hs.bounds x
  have := hs.bounds y
  have := hs.base P.D le_rfl
  omega

end TreeIndex.Profile
end

section
namespace TreeIndex.Profile

open Finset

variable {V : Type*} {P : Profile V} {s : ℕ → V} {p : V → V}

private theorem at_root (hs : P.Shape s) (x : V) :
    x = s 0 ↔ P.t x = 0 ∧ P.i x = 0 := by
  constructor
  · rintro rfl
    exact (hs.base 0 (Nat.zero_le _)).symm
  · rintro ⟨ht, hi⟩
    exact (hs.unique x ht).trans (congrArg s hi)

/-- An on-spine child, when present, is the next diameter vertex. -/
private theorem spine_child (hs : P.Shape s) (hp : P.Route s p) (x y : V) :
    ((y ≠ s 0 ∧ p y = x) ∧ P.t y = 0) ↔
      (P.t x = 0 ∧ P.i x < P.D) ∧ y = s (P.i x + 1) := by
  constructor
  · rintro ⟨⟨hne, rfl⟩, ht⟩
    have hi : P.i y ≠ 0 := fun h => hne ((at_root hs y).mpr ⟨ht, h⟩)
    have hbound := (hs.bounds y).2
    obtain ⟨hi', ht'⟩ := hs.base (P.i y - 1) (by omega)
    rw [hp.path y ht, hi']
    exact ⟨⟨ht', by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; exact hs.unique y ht⟩
  · rintro ⟨⟨ht, hi⟩, rfl⟩
    obtain ⟨hi', ht'⟩ := hs.base (P.i x + 1) hi
    refine ⟨⟨?_, ?_⟩, ht'⟩
    · intro he
      rw [he, (hs.base 0 (Nat.zero_le _)).1] at hi'
      omega
    · rw [hp.path _ ht', hi', Nat.add_sub_cancel]
      exact (hs.unique x ht).symm

variable [Fintype V] [DecidableEq V]

theorem route_degree (hs : P.Shape s) (hp : P.Route s p) (hc : P.Counts p) (x : V) :
    (parentGraph p).degree x = P.deg x := by
  obtain ⟨hi, ht⟩ := hs.base 0 (Nat.zero_le _)
  have hr : p (s 0) = s 0 := by rw [hp.path _ ht, hi, Nat.zero_sub]
  rw [parentGraph_degree p (s 0) P.left hr (route_step hs hp)]
  let children := univ.filter fun y => y ≠ s 0 ∧ p y = x
  have hoff : children.filter (fun y => P.t y ≠ 0) =
      univ.filter (fun y => P.t y ≠ 0 ∧ p y = x) := by
    ext y
    simp only [children, mem_filter, mem_univ, true_and]
    grind
  have hon : children.filter (fun y => P.t y = 0) =
      if P.t x = 0 ∧ P.i x < P.D then {s (P.i x + 1)} else ∅ := by
    ext y
    simp only [children, mem_filter, mem_univ, true_and, spine_child hs hp x y]
    split <;> simp_all only [mem_singleton, notMem_empty, and_iff_right, false_and]
  have splitCount := children.card_filter_add_card_filter_not (fun y => P.t y = 0)
  rw [hoff, hc x, hon] at splitCount
  change (if x = s 0 then 0 else 1) + children.card = P.deg x
  rw [← splitCount, ← Nat.add_assoc, deg]
  have hx := at_root hs x
  have hpos := hs.pos
  split_ifs <;> simp only [card_singleton, card_empty] <;> grind

end TreeIndex.Profile
end

section
/-! Correspondence between finite trees and profiles, preserving the vertex data. -/

namespace InverseIndex
open TreeIndex SimpleGraph Finset

variable {V : Type*} [Fintype V]

private theorem dist_le_ecc (G : SimpleGraph V) (x y : V) :
    G.dist x y ≤ eccentricity G x :=
  le_sup (f := G.dist x) (mem_univ y)

private theorem dist_le_diam (G : SimpleGraph V) (x y : V) :
    G.dist x y ≤ diameter G :=
  (dist_le_ecc G x y).trans (le_sup (f := eccentricity G) (mem_univ x))

variable [DecidableEq V]

/-- The two endpoints of the distinguished path suffice for every eccentricity. -/
private theorem route_data {P : Profile V} {s : ℕ → V} {p : V → V}
    (hs : P.Shape s) (hp : P.Route s p) (hc : P.Counts p) :
    DataOf (parentGraph p) P := by
  have hmax := Profile.route_diameter hs hp
  have hd : (parentGraph p).dist (s 0) (s P.D) = P.D := by
    obtain ⟨hi, ht⟩ := hs.base P.D le_rfl
    rw [(Profile.route_distances hs hp (s P.D)).1, Profile.left, hi, ht, Nat.add_zero]
  refine ⟨le_antisymm ?_ (hd.symm.trans_le (dist_le_diam (parentGraph p) (s 0) (s P.D))), ?_, ?_⟩
  · exact Finset.sup_le fun x _ => Finset.sup_le fun y _ => (hmax x y).trans_eq hd
  · intro x
    rw [← Profile.route_degree hs hp hc x]
    unfold valence
    exact congrArg (@SimpleGraph.degree V (parentGraph p) x) (Subsingleton.elim _ _)
  · intro x
    obtain ⟨hl, hr⟩ := Profile.route_distances hs hp x
    rw [Profile.ecc, ← hl, ← hr]
    refine le_antisymm (Finset.sup_le fun y _ => endpoint_bound (Profile.route_isTree hs hp) hmax x y)
      (max_le ?_ ?_)
    · exact dist_comm.trans_le (dist_le_ecc _ _ _)
    · exact dist_comm.trans_le (dist_le_ecc _ _ _)

theorem extract_profile
    {G : SimpleGraph V} {Δ : ℕ} (h : TreeAt G Δ) (hd : 2 ≤ Fintype.card V) :
    ∃ P : Profile V, P.Fits Δ ∧ DataOf G P := by
  obtain ⟨htree, hle, x, hx⟩ := h
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hd
  have hn : (univ : Finset V).Nonempty := ⟨u, mem_univ u⟩
  obtain ⟨a, _, ha⟩ := univ.exists_mem_eq_sup hn (eccentricity G)
  obtain ⟨b, _, hb⟩ := univ.exists_mem_eq_sup hn (G.dist a)
  have hab : diameter G = G.dist a b := ha.trans hb
  have hmax (y z : V) := (dist_le_diam G y z).trans_eq hab
  have hpos := lt_of_lt_of_le (htree.connected.pos_dist_of_ne huv) (hmax u v)
  obtain ⟨s, i, t, p, _, _, hbase, huniq, hbounds, _, hroot, hstep, hpath, hbranch⟩ :=
    coordinates htree a b hmax
  let P : Profile V := ⟨G.dist a b, i, t,
    fun y => (univ.filter fun z => t z ≠ 0 ∧ p z = y).card⟩
  have hs : P.Shape s := ⟨hpos, hbase, huniq, hbounds⟩
  have hp : P.Route s p := ⟨hpath, hbranch⟩
  have hc : P.Counts p := fun _ => rfl
  have data : DataOf G P := by
    rw [eq_parentGraph htree a p hroot hstep]
    exact route_data hs hp hc
  exact ⟨P, ⟨⟨s, hs⟩, Profile.balanced_of_route hp hc, fun y => (data.2.1 y).symm.trans_le (hle y),
    x, (data.2.1 x).symm.trans hx⟩, data⟩

theorem realize_profile
    {P : Profile V} {Δ : ℕ} (h : P.Fits Δ) :
    ∃ G : SimpleGraph V, TreeAt G Δ ∧ DataOf G P := by
  obtain ⟨⟨s, hs⟩, hb, hle, x, hx⟩ := h
  obtain ⟨p, hp, hc⟩ := (Profile.balanced_iff_route P s).mp hb
  have data := route_data hs hp hc
  exact ⟨parentGraph p, ⟨Profile.route_isTree hs hp, fun y => (data.2.1 y).trans_le (hle y),
    x, (data.2.1 x).trans hx⟩, data⟩

end InverseIndex
end
