import SpiderResults
import Mathlib.Order.Interval.Finset.Nat

/-!
# Wang's Conjecture 6.1 in terms of the connected zero forcing polynomial

Group the successful connected initial sets by cardinality. The stem is the
minimal connected vertex set containing every branch, including any degree-two
vertices needed to connect them.
-/

open SimpleGraph
open scoped Classical

namespace Spider
open Witness TreeArms

variable {p n : ℕ} {V : Type} [Fintype V] {T : SimpleGraph V}

/-- The coefficient of degree k counts vertex subsets, with no choice of forcing history. -/
noncomputable def ZCoeff (T : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {B : {B : Set V // Good T B} // Nat.card B.val = k}

/-- Evaluate the connected zero forcing polynomial at a natural number x. -/
noncomputable def ZC (T : SimpleGraph V) (x : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (Nat.card V), ZCoeff T k * x ^ k

theorem ZC_one (T : SimpleGraph V) : ZC T 1 = count T := by
  have h : Set.MapsTo
      (fun B : {B : Set V // Good T B} => Nat.card B.val)
      (Finset.univ : Finset {B : Set V // Good T B}) (Finset.Icc 1 (Nat.card V) : Finset ℕ) := by
    intro B _
    refine Finset.mem_Icc.mpr ⟨?_, Nat.card_le_card_of_injective _ Subtype.val_injective⟩
    change 1 ≤ Nat.card B.val
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr (Set.nonempty_coe_sort.mpr B.property.nonempty)
  simpa only [ZC, ZCoeff, count, one_pow, mul_one, Nat.card_eq_fintype_card,
    Finset.card_univ, Fintype.card_subtype] using (Finset.card_eq_sum_card_fiberwise h).symm

/-- On eligible trees the stem has order at least two precisely when there
are at least two distinct vertices of degree at least three. -/
theorem multiHub_iff_stem (hp : 5 ≤ p) (h : Eligible T n p) :
    MultiHub T ↔ 2 ≤ Nat.card (branchHull T) := by
  rw [Nat.card_eq_fintype_card]
  change MultiHub T ↔ 1 < Fintype.card (branchHull T)
  rw [Fintype.one_lt_card_iff_nontrivial]
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩
    rw [← deg] at hu hv
    exact ⟨⟨⟨u, branch_mem hu⟩, ⟨v, branch_mem hv⟩,
      fun he => huv (congrArg Subtype.val he)⟩⟩
  · rintro ⟨⟨x, y, hxy⟩⟩
    obtain ⟨u, hu⟩ := has_branch h.1 (by rw [h.leaf_count]; omega)
    by_contra hno
    have only (v : V) (hv : 3 ≤ Nat.card (T.neighborSet v)) : v ∈ ({u} : Set V) := by
      by_contra hne
      rw [deg] at hv hu
      exact hno ⟨v, u, hne, hv, hu⟩
    have eq (z : branchHull T) : z.val = u :=
      z.property {u} Connected.of_subsingleton only
    exact hxy (Subtype.ext ((eq x).trans (eq y).symm))

/-- Permanent dominance in Wang's notation, comparing values at one. -/
def PermanentSum (p N : ℕ) : Prop :=
  p + 2 ≤ N ∧ ∀ n, N ≤ n →
    (∃ l : Fin p → ℕ, Balanced n l) ∧
    ∀ l : Fin p → ℕ, Balanced n l →
      ∀ (V : Type) [Fintype V] (T : SimpleGraph V), Eligible T n p →
        2 ≤ Nat.card (branchHull T) → ZC T 1 < ZC (spiderGraph l) 1

theorem permanentSum_iff (hp : 5 ≤ p) (N : ℕ) :
    PermanentSum p N ↔ GraphPermanent p N := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun n hN => ⟨(h n hN).1, ?_⟩⟩
    intro l hl V iV T he hm
    simpa only [ZC_one] using (h n hN).2 l hl V T he ((multiHub_iff_stem hp he).mp hm)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun n hN => ⟨(h n hN).1, ?_⟩⟩
    intro l hl V iV T he hs
    rw [ZC_one, ZC_one]
    exact (h n hN).2 l hl V T he ((multiHub_iff_stem hp he).mpr hs)

theorem wang_conjecture_6_1 (hp : 5 ≤ p) :
    IsLeast {N | PermanentSum p N} (p * ((p - 2)^2 / 4) + 3) := by
  simp only [permanentSum_iff hp]
  exact wang_least hp

/-- Every eligible tree is bounded by a balanced spider. At the tie order
the two adjacent hubs give the only other possible isomorphism class. -/
theorem sum_maximum (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n)
    {l : Fin p → ℕ} (hl : Balanced n l) (h : Eligible T n p) :
    ZC T 1 ≤ ZC (spiderGraph l) 1 ∧
      (ZC T 1 = ZC (spiderGraph l) 1 ↔ Nonempty (T ≃g spiderGraph l) ∨
        (n = p * H p + 2 ∧ Nonempty (T ≃g twinGraph p))) := by
  simpa only [ZC_one] using graph_maximum hp hn hl h

/-- At the last tie both displayed graphs are eligible and distinct. -/
theorem last_two (hp : 5 ≤ p) {l : Fin p → ℕ} (hl : Balanced (p * H p + 2) l) :
    Eligible (spiderGraph l) (p * H p + 2) p ∧
    Eligible (twinGraph p) (p * H p + 2) p ∧
    ZC (twinGraph p) 1 = ZC (spiderGraph l) 1 ∧
    ¬ Nonempty (spiderGraph l ≃g twinGraph p) := by
  have ht := twin_stats hp
  refine ⟨eligible_spider hp hl, ⟨ht.tree, ht.order, ht.leaves⟩, ?_, ?_⟩
  · rw [ZC_one, ZC_one]
    exact tie_comparison hp hl
  · have hd : ∀ s i, 0 < single l s i := fun _ i => ((balanced_iff l).mp hl).1 i
    have hd' : ∀ s i, 0 < twinLengths p s i := fun _ _ => h_pos hp
    apply one_two_armGraph_not_iso Fintype.card_unit Fintype.card_bool
    · intro s
      rw [degree_stemV _ hd]
      simp only [complete_graph_degree, Fintype.card_unit, Fintype.card_fin]
      omega
    · intro s
      rw [degree_stemV _ hd']
      exact (twin_degrees hp s).1

end Spider
