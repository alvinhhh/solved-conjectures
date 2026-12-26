import ChainSweepTree
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config
variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V] {F : Config k V}
variable {X U W A Y : Finset V} {h n : ℕ}

/-- Even without a height estimate, strict separation forces strictly smaller children. -/
theorem Tree.lt_card (t : F.Tree h X) : h < X.card := by
  induction t with
  | leaf bad => exact Finset.card_pos.mpr (Tree.leaf bad).nonempty
  | @fork h X U W hu hw a _ right ih _ =>
    obtain ⟨w, hw'⟩ := right.nonempty
    have drop : U ⊂ X := by
      refine ⟨hu, fun hxu => ?_⟩
      have hwu := hxu (hw hw')
      have impossible := a.left hwu hw' hwu hwu
      simp at impossible
    exact lt_of_le_of_lt ih (Finset.card_lt_card drop)

theorem bounded (F : Config k V) (X : Finset V) : ∃ n, ¬ F.Tree n X :=
  ⟨X.card, fun t => (lt_irrefl _ t.lt_card)⟩

open Classical in
def rank (F : Config k V) (X : Finset V) := Nat.find (F.bounded X)

theorem rank_le_iff : F.rank X ≤ n ↔ ¬ F.Tree n X := by
  classical
  exact ⟨fun hn t => Nat.find_spec (F.bounded X) (t.truncate hn),
    fun h => Nat.find_min' (F.bounded X) h⟩

theorem lt_rank_iff : n < F.rank X ↔ F.Tree n X := by
  rw [← not_le, rank_le_iff, not_not]

theorem rank_zero_iff : F.rank X = 0 ↔ F.Sortable X := by
  rw [← Nat.le_zero, rank_le_iff]
  exact ⟨fun h => Classical.byContradiction fun hn => h (.leaf hn), fun s t => t.bad s⟩

theorem rank_mono (hu : U ⊆ X) : F.rank U ≤ F.rank X := by
  rw [rank_le_iff]
  exact fun t => (rank_le_iff.mp (le_refl (F.rank X))) (t.mono hu)

theorem rank_join (a : F.Apart U W) (hu : U ⊆ X) (hw : W ⊆ X)
    (lu : n < F.rank U) (lw : n < F.rank W) : n + 1 < F.rank X :=
  lt_rank_iff.mpr (.fork hu hw a (lt_rank_iff.mp lu) (lt_rank_iff.mp lw))

def diameter (F : Config k V) (X : Finset V) : ℝ :=
  if h : X.Nonempty then (X ×ˢ X).sup' (h.product h) (fun p => F.d p.1 p.2) else 0

theorem d_le_diameter (F : Config k V) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    F.d x y ≤ F.diameter X := by
  rw [diameter, dite_eq_left (show X.Nonempty from ⟨x, hx⟩)]
  exact Finset.le_sup' (fun p : V × V => F.d p.1 p.2)
    (Finset.mem_product.mpr ⟨hx, hy⟩ : (x,y) ∈ X ×ˢ X)

theorem diameter_attained (F : Config k V) (h : X.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ X, F.diameter X = F.d x y := by
  rw [diameter, dite_eq_left h]
  obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.exists_mem_eq_sup' (h.product h)
    (fun p : V × V => F.d p.1 p.2)
  exact ⟨x, (Finset.mem_product.mp hp).1, y, (Finset.mem_product.mp hp).2, he⟩

/-- Minimize diameter among full-rank subsets. This avoids a second minimization
over balls and gives the same or stronger inequalities for the paper's scales. -/
structure Core (F : Config k V) (n : ℕ) (X A : Finset V) : Prop where
  sub : A ⊆ X
  tree : F.Tree n A
  minimal : ∀ Y ⊆ X, F.Tree n Y → F.diameter A ≤ F.diameter Y

theorem core_exists (t : F.Tree n X) : ∃ A, F.Core n X A := by
  classical
  let P := X.powerset.filter (F.Tree n)
  have hx : X ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), t⟩
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image P F.diameter ⟨X, hx⟩
  obtain ⟨sub, tree⟩ := Finset.mem_filter.mp ha
  exact ⟨A, Finset.mem_powerset.mp sub, tree, fun Y hy ty =>
    hmin Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hy, ty⟩)⟩

theorem Core.positive (core : F.Core n X A) : 0 < F.diameter A := by
  by_contra! hn
  exact core.tree.bad (sortable_zero (fun _ hx _ hy => (F.d_le_diameter hx hy).trans hn))

theorem Core.inner (core : F.Core n X A) (hy : Y ⊆ X)
    (small : ∀ x ∈ Y, ∀ y ∈ Y, F.d x y < F.diameter A) : F.rank Y ≤ n := by
  rw [rank_le_iff]
  intro ty
  obtain ⟨x, hx, y, hy', eq⟩ := F.diameter_attained ty.nonempty
  exact (small x hx y hy').not_ge ((core.minimal Y hy ty).trans_eq eq)

theorem Core.outer (core : F.Core n X A) (top : F.rank X ≤ n+1) (hy : Y ⊆ X)
    {o : V} (ho : o ∈ A) {R : ℝ} (hr : 64 * F.diameter A ≤ R)
    (far : ∀ y ∈ Y, R ≤ 2 * F.d o y)
    (small : ∀ x ∈ Y, ∀ y ∈ Y, 32 * F.d x y < R) : F.rank Y ≤ n := by
  have gap : ∀ x ∈ A, ∀ y ∈ Y, R < 4 * F.d x y := by
    intro x hx y hy'
    linarith only [F.d_triangle o x y, F.d_le_diameter ho hx, far y hy', hr, core.positive]
  have sep : F.Apart A Y := by
    constructor
    · intro x hx y hy' z hz w hw
      linarith only [gap x hx y hy', hr, F.d_le_diameter hz hw, core.positive]
    · intro x hx y hy' z hz w hw
      linarith only [gap x hx y hy', small z hz w hw]
  exact le_of_not_gt (fun h => top.not_gt (rank_join sep core.sub hy
    (lt_rank_iff.mpr core.tree) h))

end ChainSweep.Config

#print axioms ChainSweep.Config.rank_zero_iff
#print axioms ChainSweep.Config.rank_join
#print axioms ChainSweep.Config.core_exists
#print axioms ChainSweep.Config.Core.inner
#print axioms ChainSweep.Config.Core.outer
