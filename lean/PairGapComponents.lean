import PairGapPrune
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Shrinkage to two-element supports and accounting for touched components. -/
namespace PairGap
open Finset
open scoped Classical
noncomputable section

/-- A finite labeled hypergraph with a choice of two retained vertices on each
edge. Each retained edge lies in a single block of the given partition. -/
structure Shrink (M R C : Type*) where
  men : Finset M
  labels : Finset R
  part : R → Finset M
  pair : R → Finset M
  vertex : M → C
  edge : R → C
  valid : ∀ x ∈ labels, part x ⊆ men
  kept : ∀ x ∈ labels, pair x ⊆ part x
  two : ∀ x ∈ labels, (pair x).card = 2
  same : ∀ x ∈ labels, ∀ u ∈ pair x, vertex u = edge x

namespace Shrink
variable {M R C : Type*} (F : Shrink M R C)

def blocks := F.men.image F.vertex ∪ F.labels.image F.edge
def vertices (c : C) := F.men.filter (fun u => F.vertex u = c)
def edges (c : C) := F.labels.filter (fun x => F.edge x = c)
def weight (c : C) := (F.vertices c).card + 2 * (F.edges c).card
def B := F.men.card + 2 * F.labels.card
def m := F.men.card + ∑ x ∈ F.labels, (F.part x).card

def omitted : Finset (Σ _ : R, M) :=
  F.labels.sigma (fun x => F.part x \ F.pair x)
def touched := F.omitted.image (fun z => F.edge z.1) ∪
  F.omitted.image (fun z => F.vertex z.2)
def special := F.blocks.filter (fun c =>
  (F.vertices c).card = 2 ∧ 1 ≤ (F.edges c).card ∧ (F.edges c).card ≤ 3)
def doubles := F.blocks.filter (fun c =>
  (F.vertices c).card = 2 ∧ (F.edges c).card = 2)
def b := ∑ c ∈ F.blocks \ F.special, F.weight c
def good := F.special \ F.touched
def eligible := F.labels.filter (fun x => F.edge x ∈ F.good)
def overlap (x y : R) := ∃ u ∈ F.pair x, u ∈ F.pair y

/-- The two-man obstruction from Xu §7.4. -/
def NoReturn : Prop :=
  ∀ s : Finset M, s.card = 2 →
    (∀ x ∈ F.labels, ∀ u ∈ F.part x, u ∈ s → F.part x = s) →
    (F.labels.filter (fun x => F.part x = s)).card ≤ 1

theorem incidence : F.m = F.B + F.omitted.card := by
  have h : (∑ x ∈ F.labels, (F.part x).card) =
      ∑ x ∈ F.labels, (2 + (F.part x \ F.pair x).card) := by
    apply sum_congr rfl
    intro x hx
    rw [card_sdiff_of_subset (F.kept x hx)]
    have := card_le_card (F.kept x hx)
    have := F.two x hx
    omega
  unfold m B omitted
  rw [h, sum_add_distrib, card_sigma, sum_const, Nat.nsmul_eq_mul]
  omega

theorem touch_bound : F.touched.card ≤ 2 * F.omitted.card := by
  unfold touched
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem total : (∑ c ∈ F.blocks, F.weight c) = F.B := by
  have hm : (∑ c ∈ F.blocks, (F.vertices c).card) = F.men.card :=
    (card_eq_sum_card_fiberwise (f := F.vertex) (s := F.men) (t := F.blocks)
      (fun _ h => mem_union_left _ (mem_image_of_mem _ h))).symm
  have hr : (∑ c ∈ F.blocks, (F.edges c).card) = F.labels.card :=
    (card_eq_sum_card_fiberwise (f := F.edge) (s := F.labels) (t := F.blocks)
      (fun _ h => mem_union_right _ (mem_image_of_mem _ h))).symm
  unfold weight B
  rw [sum_add_distrib, ← mul_sum, hm, hr]

theorem omitted_touch {x : R} {u : M} (hx : x ∈ F.labels)
    (hu : u ∈ F.part x) (hn : u ∉ F.pair x) :
    F.edge x ∈ F.touched ∧ F.vertex u ∈ F.touched := by
  have inc : (⟨x,u⟩ : Σ _ : R, M) ∈ F.omitted :=
    mem_sigma.mpr ⟨hx, mem_sdiff.mpr ⟨hu, hn⟩⟩
  exact ⟨mem_union_left _ (mem_image_of_mem (fun z => F.edge z.1) inc),
    mem_union_right _ (mem_image_of_mem (fun z => F.vertex z.2) inc)⟩

theorem intact {c : C} (hn : c ∉ F.touched) (ht : (F.vertices c).card = 2)
    {x : R} (hx : x ∈ F.labels) (he : F.edge x = c) :
    F.part x = F.vertices c := by
  have h : F.pair x ⊆ F.vertices c := by
    intro u hu
    exact mem_filter.mpr ⟨F.valid x hx (F.kept x hx hu), (F.same x hx u hu).trans he⟩
  have eq := eq_of_subset_of_card_le h (by rw [ht, F.two x hx])
  rw [← eq]
  apply Subset.antisymm _ (F.kept x hx)
  intro u hu
  by_contra hnu
  exact hn (he ▸ (F.omitted_touch hx hu hnu).1)

theorem linked {c : C} (hn : c ∉ F.touched)
    {x : R} (hx : x ∈ F.labels) {u : M} (hu : u ∈ F.part x)
    (hv : u ∈ F.vertices c) : F.edge x = c := by
  have eq := (mem_filter.mp hv).2
  by_cases k : u ∈ F.pair x
  · exact (F.same x hx u k).symm.trans eq
  exact (hn (eq ▸ (F.omitted_touch hx hu k).2)).elim

theorem single (nr : F.NoReturn) {c : C}
    (hn : c ∉ F.touched) (ht : (F.vertices c).card = 2) :
    (F.edges c).card ≤ 1 := by
  have h := nr (F.vertices c) ht (fun _ hx _ hu hv =>
    F.intact hn ht hx (F.linked hn hx hu hv))
  refine (card_le_card ?_).trans h
  intro x hx
  obtain ⟨hl, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hl, F.intact hn ht hl he⟩

theorem double_bound (nr : F.NoReturn) : F.doubles.card ≤ 2 * F.omitted.card := by
  refine (card_le_card ?_).trans F.touch_bound
  intro c hc
  obtain ⟨_, ht, he⟩ := mem_filter.mp hc
  by_contra hn
  have := F.single nr hn ht
  omega

theorem good_sizes (nr : F.NoReturn) {c : C} (h : c ∈ F.good) :
    (F.vertices c).card = 2 ∧ (F.edges c).card = 1 := by
  obtain ⟨hs, hn⟩ := mem_sdiff.mp h
  obtain ⟨_, ht, he, _⟩ := mem_filter.mp hs
  exact ⟨ht, le_antisymm (F.single nr hn ht) he⟩

theorem eligible_count (nr : F.NoReturn) : F.eligible.card = F.good.card := by
  unfold eligible
  rw [← sum_card_fiberwise_eq_card_filter]
  change (∑ c ∈ F.good, (F.edges c).card) = _
  rw [sum_const_nat (fun c hc => (F.good_sizes nr hc).2), mul_one]

theorem component_bound (nr : F.NoReturn) :
    F.B ≤ F.b + 4 * F.eligible.card + 16 * F.omitted.card := by
  have t : F.good ⊆ F.special := sdiff_subset
  have s : F.special ⊆ F.blocks := filter_subset _ _
  have rem : F.special \ F.good ⊆ F.touched := by
    intro c hc
    obtain ⟨h, k⟩ := mem_sdiff.mp hc
    by_contra hn
    exact k (mem_sdiff.mpr ⟨h, hn⟩)
  have estimate : (∑ c ∈ F.special \ F.good, F.weight c) ≤
      (F.special \ F.good).card * 8 := by
    have e : ∀ c ∈ F.special \ F.good, F.weight c ≤ 8 := by
      intro c hc
      obtain ⟨_, ht, _, h⟩ := mem_filter.mp (mem_sdiff.mp hc).1
      unfold weight
      omega
    simpa only [Nat.nsmul_eq_mul] using sum_le_card_nsmul _ _ _ e
  have cost : (∑ c ∈ F.good, F.weight c) = F.good.card * 4 := by
    apply sum_const_nat
    intro c hc
    obtain ⟨ht, he⟩ := F.good_sizes nr hc
    unfold weight
    omega
  have first : F.b + (∑ c ∈ F.special, F.weight c) = F.B :=
    (sum_sdiff s).trans F.total
  have second := sum_sdiff (f := F.weight) t
  have := (card_le_card rem).trans F.touch_bound
  rw [F.eligible_count nr]
  omega

def PrivateBinary (x : R) : Prop :=
  x ∈ F.labels ∧ (F.part x).card = 2 ∧
  ∀ y ∈ F.labels, x ≠ y → Disjoint (F.part x) (F.part y)

theorem private_eligible (nr : F.NoReturn) {x : R} (hx : x ∈ F.eligible) :
    F.PrivateBinary x := by
  obtain ⟨hl,hg⟩ := mem_filter.mp hx
  have hn := (mem_sdiff.mp hg).2
  obtain ⟨ht, he⟩ := F.good_sizes nr hg
  have eq := F.intact hn ht hl rfl
  refine ⟨hl, by rw [eq, ht], ?_⟩
  intro y hy hne
  apply disjoint_left.mpr
  intro u hu hv
  have k := F.linked hn hy hv (eq ▸ hu)
  exact hne ((card_le_one.mp he.le) x (mem_filter.mpr ⟨hl, rfl⟩)
    y (mem_filter.mpr ⟨hy, k⟩))

theorem free_eligible (nr : F.NoReturn) :
    ∀ x ∈ F.labels, ∀ y ∈ F.labels, x ≠ y → x ∈ F.eligible ∨ y ∈ F.eligible →
      ¬ F.overlap x y := by
  rintro x hx y hy hne h ⟨u,hu,hv⟩
  rcases h with h | h
  · exact disjoint_left.mp ((F.private_eligible nr h).2.2 y hy hne)
      (F.kept x hx hu) (F.kept y hy hv)
  · exact disjoint_left.mp ((F.private_eligible nr h).2.2 x hx (Ne.symm hne))
      (F.kept y hy hv) (F.kept x hx hu)

end Shrink
end
end PairGap

#print axioms PairGap.Shrink
#print axioms PairGap.Shrink.blocks
#print axioms PairGap.Shrink.vertices
#print axioms PairGap.Shrink.edges
#print axioms PairGap.Shrink.weight
#print axioms PairGap.Shrink.B
#print axioms PairGap.Shrink.m
#print axioms PairGap.Shrink.omitted
#print axioms PairGap.Shrink.touched
#print axioms PairGap.Shrink.special
#print axioms PairGap.Shrink.doubles
#print axioms PairGap.Shrink.b
#print axioms PairGap.Shrink.good
#print axioms PairGap.Shrink.eligible
#print axioms PairGap.Shrink.overlap
#print axioms PairGap.Shrink.NoReturn
#print axioms PairGap.Shrink.incidence
#print axioms PairGap.Shrink.touch_bound
#print axioms PairGap.Shrink.total
#print axioms PairGap.Shrink.omitted_touch
#print axioms PairGap.Shrink.intact
#print axioms PairGap.Shrink.linked
#print axioms PairGap.Shrink.single
#print axioms PairGap.Shrink.double_bound
#print axioms PairGap.Shrink.good_sizes
#print axioms PairGap.Shrink.eligible_count
#print axioms PairGap.Shrink.component_bound
#print axioms PairGap.Shrink.PrivateBinary
#print axioms PairGap.Shrink.private_eligible
#print axioms PairGap.Shrink.free_eligible
