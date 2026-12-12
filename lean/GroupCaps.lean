import CappedDynamics
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Lindahl equilibrium with a shared set of admissible project bundles. -/
noncomputable section
namespace GroupCaps

variable {I J : Type}

structure Domain [DecidableEq J] (D : (J → ℝ) → Prop) : Prop where
  closed : IsClosed {x | D x}
  convex : Convex ℝ {x | D x}
  zero : D 0
  nonneg : ∀ x, D x → ∀ j, 0 ≤ x j
  down : ∀ u v, D v → (∀ j, 0 ≤ u j) → (∀ j, u j ≤ v j) → D u
  active : ∀ j : J, ∃ t : ℝ, 0 < t ∧ D (fun k => if k = j then t else 0)

variable [Fintype J]

/-- Each coordinate is feasible alone. Does this suffice for all common
bundles whose total project cost fits the public budget? -/
def BoxTest [DecidableEq J] (D : (J → ℝ) → Prop) (T : ℝ) : Prop :=
  ∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∑ j, x j) ≤ T →
    (∀ j, D (fun k => if k = j then x j else 0)) → D x

variable [Fintype I]

/-- Prices are personalized, and the producer can supply every nonnegative
bundle. Individual comparisons face D and the personal budget only. -/
structure Equilibrium (D : (J → ℝ) → Prop) (B : I → ℝ) (v : I → J → ℝ)
    (x : J → ℝ) (p : I → J → ℝ) : Prop where
  feasible : D x
  cost : (∑ j, x j) ≤ ∑ i, B i
  nonneg : ∀ i j, 0 ≤ p i j
  supply : ∀ j, (∑ i, p i j) ≤ 1
  clearing : ∀ j, 0 < x j → (∑ i, p i j) = 1
  affordable : ∀ i, (∑ j, p i j * x j) ≤ B i
  demand : ∀ i y, D y → (∑ j, p i j * y j) ≤ B i →
    (∑ j, v i j * y j) ≤ ∑ j, v i j * x j

def WeakCore (D : (J → ℝ) → Prop) (B : I → ℝ) (v : I → J → ℝ) (x : J → ℝ) : Prop :=
  D x ∧ (∑ j, x j) ≤ ∑ i, B i ∧
  ∀ S : Finset I, S.Nonempty → ∀ y, D y → (∑ j, y j) ≤ ∑ i ∈ S, B i →
    ¬ ∀ i ∈ S, (∑ j, v i j * x j) < ∑ j, v i j * y j

def EveryMarket (I : Type) [Fintype I] (D : (J → ℝ) → Prop) (T : ℝ) : Prop :=
  ∀ (B : I → ℝ) (v : I → J → ℝ), (∀ i, 0 < B i) → (∑ i, B i) = T →
    (∀ i j, 0 ≤ v i j) → (∀ j, ∃ i, 0 < v i j) →
    ∃ x p, Equilibrium D B v x p

def EveryCore (I : Type) [Fintype I] (D : (J → ℝ) → Prop) (T : ℝ) : Prop :=
  ∀ (B : I → ℝ) (v : I → J → ℝ), (∀ i, 0 < B i) → (∑ i, B i) = T →
    (∀ i j, 0 < v i j) → ∃ x, WeakCore D B v x

variable {D : (J → ℝ) → Prop} {T : ℝ} {B : I → ℝ} {v : I → J → ℝ}
    {x : J → ℝ} {p : I → J → ℝ}

theorem Equilibrium.weakCore (h : Equilibrium D B v x p)
    (hn : ∀ y, D y → ∀ j, 0 ≤ y j) : WeakCore D B v x := by
  refine ⟨h.feasible, h.cost, ?_⟩
  intro S hS y hy hcost hstrict
  have lt : (∑ i ∈ S, B i) < ∑ i ∈ S, ∑ j, p i j * y j := by
    apply Finset.sum_lt_sum_of_nonempty hS
    intro i hi
    exact lt_of_not_ge fun he => (hstrict i hi).not_ge (h.demand i y hy he)
  apply lt.not_ge
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hcost
  rw [← Finset.sum_mul]
  have hp : (∑ i ∈ S, p i j) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => h.nonneg i j)).trans (h.supply j)
  exact mul_le_of_le_one_left (hn y hy j) hp

theorem EveryMarket.everyCore [Nonempty I] (h : EveryMarket I D T)
    (hn : ∀ y, D y → ∀ j, 0 ≤ y j) : EveryCore I D T := by
  intro b a hb ht hv
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨u, q, hq⟩ := h b a hb ht (fun i j => (hv i j).le) (fun j => ⟨i, hv i j⟩)
  exact ⟨u, hq.weakCore hn⟩

variable [DecidableEq J]

omit [Fintype J] in
/-- The axis sections are closed intervals, possibly unbounded. -/
theorem Domain.axis_bound (h : Domain D) (j : J) :
    ∃ c : Option ℝ, (∀ r, c = some r → 0 < r) ∧
      ∀ t : ℝ, 0 ≤ t → (D (fun k => if k = j then t else 0) ↔
        ∀ r, c = some r → t ≤ r) := by
  let e (t : ℝ) : J → ℝ := fun k => if k = j then t else 0
  let A : Set ℝ := {t | D (e t)}
  obtain ⟨r, hr, hDr⟩ := h.active j
  have hrA : r ∈ A := hDr
  have hdown : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ∈ A → s ∈ A := by
    intro s t hs hst ht
    apply h.down (e s) (e t) ht
    · intro k
      dsimp [e]
      split
      · exact hs
      · exact le_rfl
    · intro k
      dsimp [e]
      split
      · exact hst
      · exact le_rfl
  by_cases hb : BddAbove A
  · have hcont : Continuous e := by
      apply continuous_pi
      intro k
      by_cases hk : k = j
      · simpa [e, hk] using (continuous_id' : Continuous (fun t : ℝ => t))
      · simpa [e, hk] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    have hc : IsClosed A := h.closed.preimage hcont
    have hmem := hc.csSup_mem ⟨r, hrA⟩ hb
    refine ⟨some (sSup A), ?_, ?_⟩
    · rintro s hs
      cases hs
      exact hr.trans_le (le_csSup hb hrA)
    · intro t ht
      constructor
      · intro hd u hu
        cases hu
        exact le_csSup hb (show t ∈ A from hd)
      · intro hu
        exact hdown ht (hu _ rfl) hmem
  · refine ⟨none, by simp, ?_⟩
    intro t ht
    obtain ⟨s, hs, hlt⟩ := not_bddAbove_iff.mp hb t
    exact ⟨by simp, fun _ => hdown ht hlt.le hs⟩

/-- Run the box algorithm on the axis sections. Its comparison bundles
include the entire admissible domain, even beyond the public budget. -/
theorem BoxTest.everyMarket [Nonempty I] (htest : BoxTest D T)
    (h : Domain D) : EveryMarket I D T := by
  intro b a hb ht hv hs
  choose C hC haxis using h.axis_bound
  have hinst : Funding.Instance a b C := ⟨hb, hC, hv, hs⟩
  obtain ⟨u, q, hq, _, _⟩ := hinst.converges.2
  have hu : D u := htest u hq.nonneg (hq.budget.trans_eq ht)
    (fun j => (haxis j _ (hq.nonneg j)).mpr (hq.capped j))
  refine ⟨u, q, hu, hq.budget, hq.price_nonneg, fun j => (hq.sum_price j).le,
    fun j _ => hq.sum_price j, hq.affordable, ?_⟩
  intro i y hy hcost
  apply hq.optimal i y (h.nonneg y hy) _ hcost
  intro j
  apply (haxis j _ (h.nonneg y hy j)).mp
  apply h.down _ y hy
  · intro k
    split
    · exact h.nonneg y hy j
    · exact le_rfl
  · intro k
    by_cases hk : k = j
    · simp [hk]
    · simpa [hk] using h.nonneg y hy k

end GroupCaps
end

noncomputable section

namespace GroupCaps

def SetCaps {J R : Type} (S : R → Finset J) (C : R → ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ r, ∑ j ∈ S r, x j ≤ C r

variable {J R : Type} [Fintype J] [Fintype R] [DecidableEq J]

theorem set_geometry (S : R → Finset J) (C : R → ℝ) (hC : ∀ r, 0 < C r) :
    IsClosed {x | SetCaps S C x} ∧ Convex ℝ {x | SetCaps S C x} ∧ SetCaps S C 0 ∧
    (∀ u v, SetCaps S C v → (∀ j, 0 ≤ u j) → (∀ j, u j ≤ v j) → SetCaps S C u) ∧
    ∀ j : J, ∃ t : ℝ, 0 < t ∧ SetCaps S C (fun k => if k = j then t else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold SetCaps
    rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun j => ?_) (isClosed_iInter fun r => ?_)
    · exact isClosed_le continuous_const (continuous_apply j)
    · exact isClosed_le (continuous_finsetSum (S r) fun j _ => continuous_apply j)
        continuous_const
  · intro x hx y hy a b ha hb hab
    refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
    intro r
    change ∑ j ∈ S r, (a * x j + b * y j) ≤ C r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ a * C r + b * C r :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 r) ha) (mul_le_mul_of_nonneg_left (hy.2 r) hb)
      _ = C r := by rw [← add_mul, hab, one_mul]
  · exact ⟨fun _ => le_rfl, fun r => by simpa using (hC r).le⟩
  · intro u v hv hu huv
    exact ⟨hu, fun r => (Finset.sum_le_sum fun j _ => huv j).trans (hv.2 r)⟩
  · -- Including 1 keeps the minimum defined even when there are no groups.
    let bounds := insert 1 (Finset.univ.image C)
    have hne : bounds.Nonempty := Finset.insert_nonempty _ _
    let t := bounds.min' hne
    have ht : 0 < t := by
      rcases Finset.mem_insert.mp (Finset.min'_mem bounds hne) with h | h
      · exact lt_of_lt_of_eq zero_lt_one h.symm
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
        exact lt_of_lt_of_eq (hC r) hr
    intro j
    have hn : ∀ k : J, 0 ≤ if k = j then t else 0 := fun k => by
      split
      · exact ht.le
      · exact le_rfl
    refine ⟨t, ht, hn, fun r => ?_⟩
    calc
      _ ≤ ∑ k : J, (if k = j then t else 0) := Finset.sum_le_univ_sum_of_nonneg hn
      _ = t := Fintype.sum_ite_eq' j (fun _ => t)
      _ ≤ C r := Finset.min'_le bounds _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem C (Finset.mem_univ r)))

end GroupCaps

noncomputable section

namespace GroupCaps

variable {J R : Type} [DecidableEq J] [Fintype R]

/-- Single-coordinate capacity, including the total budget for uncovered coordinates. -/
def axisCap (S : R → Finset J) (C : R → ℝ) (T : ℝ) (j : J) : ℝ :=
  (insert T ((Finset.univ.filter fun r => j ∈ S r).image C)).min'
    (Finset.insert_nonempty _ _)

theorem le_axisCap_iff (S : R → Finset J) (C : R → ℝ) (T : ℝ) (j : J) (t : ℝ) :
    t ≤ axisCap S C T j ↔ t ≤ T ∧ ∀ r, j ∈ S r → t ≤ C r := by
  simp [axisCap]

variable [Fintype J]

theorem formula (S : R → Finset J) (C : R → ℝ) (hC : ∀ r, 0 < C r)
    (T : ℝ) (hT : 0 < T) :
    (∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∑ j, x j) ≤ T →
      (∀ j, SetCaps S C (fun k => if k = j then x j else 0)) → SetCaps S C x) ↔
    ∀ r, min T (∑ j ∈ S r, axisCap S C T j) ≤ C r := by
  constructor
  · intro h r
    let w := axisCap S C T
    let W := ∑ j ∈ S r, w j
    change min T W ≤ C r
    rcases le_or_gt W 0 with hW | hW
    · exact (min_le_right T W).trans (hW.trans (hC r).le)
    -- Scale the row's individual capacities to attain its largest possible sum.
    let a := min T W / W
    have ha : 0 ≤ a := div_nonneg (le_min hT.le hW.le) hW.le
    have ha1 : a ≤ 1 := (div_le_one hW).mpr (min_le_right _ _)
    have hw (j : J) : 0 ≤ w j :=
      (le_axisCap_iff S C T j 0).mpr ⟨hT.le, fun s _ => (hC s).le⟩
    let x := fun j => if j ∈ S r then a * w j else 0
    have hx (j : J) : 0 ≤ x j := by
      by_cases hj : j ∈ S r
      · simpa only [x, ite_eq_left hj] using mul_nonneg ha (hw j)
      · simp [x, hj]
    have hsum : ∑ j ∈ S r, x j = min T W := by
      calc
        _ = ∑ j ∈ S r, a * w j := Finset.sum_congr rfl fun j hj => ite_eq_left hj
        _ = a * W := (Finset.mul_sum _ _ _).symm
        _ = min T W := div_mul_cancel₀ _ hW.ne'
    have htotal : ∑ j, x j ≤ T := by
      have heq : ∑ j ∈ S r, x j = ∑ j, x j :=
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hj => ite_eq_right hj
      rw [← heq, hsum]
      exact min_le_left _ _
    have haxis (j : J) : SetCaps S C (fun k => if k = j then x j else 0) := by
      refine ⟨fun k => ?_, fun s => ?_⟩
      · change 0 ≤ if k = j then x j else 0
        split
        · exact hx j
        · exact le_rfl
      · rw [Finset.sum_ite_eq' (S s) j (fun _ => x j)]
        split
        next hjs =>
          have hxw : x j ≤ w j := by
            by_cases hj : j ∈ S r
            · simpa only [x, ite_eq_left hj, one_mul] using mul_le_mul_of_nonneg_right ha1 (hw j)
            · simpa only [x, ite_eq_right hj] using hw j
          exact hxw.trans (((le_axisCap_iff S C T j (w j)).mp le_rfl).2 s hjs)
        next => exact (hC s).le
    exact hsum ▸ (h x hx htotal haxis).2 r
  · intro hb x hx htotal haxis
    refine ⟨hx, fun r => ?_⟩
    apply le_trans _ (hb r)
    refine le_min ((Finset.sum_le_univ_sum_of_nonneg hx).trans htotal) ?_
    refine Finset.sum_le_sum fun j _ => (le_axisCap_iff S C T j (x j)).mpr ⟨?_, ?_⟩
    · exact (Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ j)).trans htotal
    · intro s hjs
      have hs := (haxis j).2 s
      rw [Finset.sum_ite_eq' (S s) j (fun _ => x j), ite_eq_left hjs] at hs
      exact hs

end GroupCaps

noncomputable section

namespace GroupCaps

/-- If every single coordinate is feasible but the full vector fails, two
disjoint feasible parts already witness failure under addition. -/
theorem split_failure {J : Type} [Fintype J] [DecidableEq J]
    (D : (J → ℝ) → Prop) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (h0 : D 0)
    (haxis : ∀ j, D (fun k => if k = j then x j else 0)) (hbad : ¬ D x) :
    ∃ y z : J → ℝ, D y ∧ D z ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, 0 ≤ z j) ∧
      (∀ j, y j = 0 ∨ z j = 0) ∧ (∀ j, y j + z j ≤ x j) ∧
      ¬ D (fun j => y j + z j) := by
  let cut (s : Finset J) : J → ℝ := fun k => if k ∈ s then x k else 0
  by_contra h
  suffices hall : ∀ s : Finset J, D (cut s) by
    apply hbad
    simpa [cut] using hall Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hempty : cut ∅ = 0 := by
      funext k
      simp [cut]
    rw [hempty]
    exact h0
  | @insert j s hj ih =>
    let a : J → ℝ := fun k => if k = j then x j else 0
    have heq : (fun k => cut s k + a k) = cut (insert j s) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [cut, a, hj]
      · simp [cut, a, hk]
    by_contra hfail
    apply h
    refine ⟨cut s, a, ih, haxis j, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp [cut]
      split
      · exact hx k
      · exact le_rfl
    · intro k
      dsimp [a]
      split
      · exact hx j
      · exact le_rfl
    · intro k
      by_cases hk : k = j
      · subst k
        exact Or.inl (ite_eq_right hj)
      · exact Or.inr (ite_eq_right hk)
    · intro k
      calc
        cut s k + a k = cut (insert j s) k := congrFun heq k
        _ ≤ x k := by
          dsimp [cut]
          split
          · exact le_rfl
          · exact hx k
    · rw [heq]
      exact hfail

end GroupCaps

end

namespace GroupCaps

noncomputable section

/-- A closed convex lower set in the nonnegative orthant admits a nonnegative
separating functional at every point of the orthant outside it. -/
theorem separate {J : Type} [Fintype J] (D : (J → ℝ) → Prop)
    (hd : IsClosed {x | D x}) (hc : Convex ℝ {x | D x})
    (hn : ∀ x, D x → ∀ j, 0 ≤ x j)
    (down : ∀ u v : J → ℝ, D v → (∀ j, 0 ≤ u j) → (∀ j, u j ≤ v j) → D u)
    (z : J → ℝ) (hz : ∀ j, 0 ≤ z j) (hbad : ¬ D z) :
    ∃ (a : J → ℝ) (K : ℝ), (∀ j, 0 ≤ a j) ∧
      (∀ x, D x → ∑ j, a j * x j ≤ K) ∧ K < ∑ j, a j * z j := by
  classical
  obtain ⟨f, K, hD, hK⟩ := geometric_hahn_banach_closed_point (x := z) hc hd hbad
  let b : J → ℝ := fun j => f (Pi.single j 1)
  have expand (x : J → ℝ) : f x = ∑ j, b j * x j := by
    calc
      f x = f (∑ j, x j • (Pi.single j 1 : J → ℝ)) := by
        simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      _ = ∑ j, b j * x j := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ =>
          (map_smul f (x j) (Pi.single j 1)).trans (mul_comm (x j) (b j))
  refine ⟨fun j => max (b j) 0, K, fun j => le_max_right _ _, ?_, ?_⟩
  · intro x hx
    -- Dropping coordinates with negative coefficients keeps the point in D.
    let y : J → ℝ := fun j => if 0 ≤ b j then x j else 0
    have bounds (j : J) : 0 ≤ y j ∧ y j ≤ x j := by
      dsimp only [y]
      split
      · exact ⟨hn x hx j, le_rfl⟩
      · exact ⟨le_rfl, hn x hx j⟩
    have hy := down y x hx (fun j => (bounds j).1) (fun j => (bounds j).2)
    calc
      ∑ j, max (b j) 0 * x j = ∑ j, b j * y j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : 0 ≤ b j
        · rw [max_eq_left h, show y j = x j from ite_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), show y j = 0 from ite_eq_right h, zero_mul, mul_zero]
      _ = f y := (expand y).symm
      _ ≤ K := (hD y hy).le
  · rw [expand z] at hK
    exact hK.trans_le (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hz j))

end

end GroupCaps

noncomputable section

namespace GroupCaps

private theorem splitBudget {I : Type} [Fintype I] [Nontrivial I]
    (p q : I) {r s T : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hlt : r + s < T) :
    ∃ B : I → ℝ, (∀ i, 0 < B i) ∧ (∑ i, B i) = T ∧ r ≤ B p ∧ s ≤ B q := by
  classical
  have hn : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (T - (r + s)) / Fintype.card I
  have hc : 0 < c := div_pos (sub_pos.mpr hlt) hn
  have htotal : (Fintype.card I : ℝ) * c = T - (r + s) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn.ne'
  have hp (i : I) : 0 ≤ (if i = p then r else 0) := by
    split
    · exact hr
    · exact le_rfl
  have hq (i : I) : 0 ≤ (if i = q then s else 0) := by
    split
    · exact hs
    · exact le_rfl
  refine ⟨fun i => (if i = p then r else 0) + (if i = q then s else 0) + c,
    fun i => add_pos_of_nonneg_of_pos (add_nonneg (hp i) (hq i)) hc, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, htotal]
    simp
  · simp only [ite_true]
    exact (le_add_of_nonneg_right (hq p)).trans (le_add_of_nonneg_right hc.le)
  · simp only [ite_true]
    exact (le_add_of_nonneg_left (hp q)).trans (le_add_of_nonneg_right hc.le)

private theorem choosePerturbation {K S T : ℝ} (hK : 0 ≤ K) (hS : K < S)
    (hT : 0 < T) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ K + 2 * d * T < (1 - d) * S := by
  have hden : 0 < S + 2 * T + 1 := by linarith
  let d := (S - K) / (S + 2 * T + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hS) hden
  have he : d * (S + 2 * T + 1) = S - K := div_mul_cancel₀ _ hden.ne'
  exact ⟨d, hd, (div_lt_one hden).2 (by linarith), by linarith only [he, hd]⟩

theorem obstruction {I J : Type} [Fintype I] [Nontrivial I] [Fintype J]
    (D : (J → ℝ) → Prop) (T : ℝ) (hT : 0 < T)
    (down : ∀ u v : J → ℝ, D v → (∀ j, 0 ≤ u j) → (∀ j, u j ≤ v j) → D u)
    (y z a : J → ℝ) (K : ℝ) (hy : D y) (hz : D z)
    (hyn : ∀ j, 0 ≤ y j) (hzn : ∀ j, 0 ≤ z j)
    (hd : ∀ j, y j = 0 ∨ z j = 0) (ht : ∑ j, (y j + z j) ≤ T)
    (ha : ∀ j, 0 ≤ a j) (hk : ∀ x, D x → ∑ j, a j * x j ≤ K)
    (hgap : K < ∑ j, a j * (y j + z j)) :
    ∃ (B : I → ℝ) (v : I → J → ℝ),
      (∀ i, 0 < B i) ∧ (∑ i, B i) = T ∧ (∀ i j, 0 < v i j) ∧
      ∀ x, D x → (∑ j, x j) ≤ T → ∃ (i : I) (u : J → ℝ),
        D u ∧ (∑ j, u j) ≤ B i ∧ (∑ j, v i j * x j) < ∑ j, v i j * u j := by
  classical
  have hK : 0 ≤ K :=
    (Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hyn j)).trans (hk y hy)
  obtain ⟨d, hd0, hd1, hstrict⟩ := choosePerturbation hK hgap hT
  have hscale : 0 ≤ 1 - d := sub_nonneg.mpr hd1.le
  have hsmall : 1 - d < 1 := sub_lt_self _ hd0
  have hmass : (1 - d) * (∑ j, y j) + (1 - d) * (∑ j, z j) < T := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left ht hscale).trans_lt (mul_lt_of_lt_one_left hT hsmall)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne I
  obtain ⟨B, hB, hBT, hp, hq⟩ := splitBudget p q
    (mul_nonneg hscale (Finset.sum_nonneg fun j _ => hyn j))
    (mul_nonneg hscale (Finset.sum_nonneg fun j _ => hzn j)) hmass
  -- The two agents split the coefficients of a and each gets a positive increment.
  let w (j : J) := if y j = 0 then 0 else a j
  let v (i : I) (j : J) := (if i = p then w j else a j - w j) + d
  have hv (i : I) (j : J) : 0 < v i j := by
    apply add_pos_of_nonneg_of_pos _ hd0
    by_cases h : y j = 0 <;> by_cases hi : i = p <;> simp [w, h, hi, ha j]
  refine ⟨B, v, hB, hBT, hv, ?_⟩
  intro x hx hxt
  by_contra h
  -- If nobody can improve, each scaled deviation bounds the value at x from below.
  have bound (i : I) (t : J → ℝ) (hD : D t) (hn : ∀ j, 0 ≤ t j)
      (hb : (1 - d) * (∑ j, t j) ≤ B i) (hval : ∀ j, a j * t j ≤ v i j * t j) :
      (1 - d) * (∑ j, a j * t j) ≤ ∑ j, v i j * x j := by
    have hu : D (fun j => (1 - d) * t j) :=
      down _ t hD (fun j => mul_nonneg hscale (hn j))
        (fun j => mul_le_of_le_one_left (hn j) hsmall.le)
    have hcost : (∑ j, (1 - d) * t j) ≤ B i := by
      rw [← Finset.mul_sum]
      exact hb
    calc
      _ = ∑ j, (1 - d) * (a j * t j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j, v i j * ((1 - d) * t j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [mul_left_comm (v i j)]
        exact mul_le_mul_of_nonneg_left (hval j) hscale
      _ ≤ ∑ j, v i j * x j :=
        le_of_not_gt fun hlt => h ⟨i, _, hu, hcost, hlt⟩
  have hpy := bound p y hy hyn hp (by
    intro j
    by_cases hzero : y j = 0
    · simp [hzero]
    · simp only [v, ite_true, w, ite_eq_right hzero]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd0.le) (hyn j))
  have hqz := bound q z hz hzn hq (by
    intro j
    rcases hd j with hzero | hzero
    · simp only [v, ite_eq_right hpq.symm, w, ite_eq_left hzero, sub_zero]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd0.le) (hzn j)
    · simp [hzero])
  apply (not_le_of_gt hstrict)
  calc
    _ = (1 - d) * (∑ j, a j * y j) + (1 - d) * (∑ j, a j * z j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ (∑ j, v p j * x j) + (∑ j, v q j * x j) := add_le_add hpy hqz
    _ = (∑ j, a j * x j) + 2 * d * (∑ j, x j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [v, ite_true, ite_eq_right hpq.symm]
      ring
    _ ≤ K + 2 * d * T :=
      add_le_add (hk x hx) (mul_le_mul_of_nonneg_left hxt (mul_nonneg zero_le_two hd0.le))

end GroupCaps

/-! The exact domain test, including the converse for each fixed population. -/
noncomputable section
namespace GroupCaps

variable {J : Type} [Fintype J] [DecidableEq J]
    {D : (J → ℝ) → Prop} {T : ℝ}

/-- A failed test has a strictly positive profile on which every allocation
can be improved upon by some singleton with its own endowment. -/
theorem singleton_failure (I : Type) [Fintype I] [Nontrivial I]
    (h : Domain D) (hT : 0 < T) (hf : ¬ BoxTest D T) :
    ∃ (B : I → ℝ) (v : I → J → ℝ), (∀ i, 0 < B i) ∧ (∑ i, B i) = T ∧
      (∀ i j, 0 < v i j) ∧ ∀ x, D x → (∑ j, x j) ≤ T →
        ∃ (i : I) (u : J → ℝ), D u ∧ (∑ j, u j) ≤ B i ∧
          (∑ j, v i j * x j) < ∑ j, v i j * u j := by
  unfold BoxTest at hf
  push Not at hf
  obtain ⟨x, hx, hxt, haxis, hbad⟩ := hf
  obtain ⟨y, z, hy, hz, hyn, hzn, hd, hle, hfail⟩ :=
    split_failure D x hx h.zero haxis hbad
  obtain ⟨a, K, ha, hk, hg⟩ :=
    separate D h.closed h.convex h.nonneg h.down (fun j => y j + z j)
      (fun j => add_nonneg (hyn j) (hzn j)) hfail
  exact obstruction D T hT h.down y z a K hy hz hyn hzn hd
    ((Finset.sum_le_sum (fun j _ => hle j)).trans hxt) ha hk hg

variable (I : Type) [Fintype I] [Nontrivial I]

theorem core_iff (h : Domain D) (hT : 0 < T) :
    EveryCore I D T ↔ BoxTest D T := by
  refine ⟨?_, fun ht => (ht.everyMarket (I := I) h).everyCore h.nonneg⟩
  intro hall
  by_contra hfail
  obtain ⟨B, v, hb, ht, hv, hs⟩ := singleton_failure I h hT hfail
  obtain ⟨x, hdx, hcost, hcore⟩ := hall B v hb ht hv
  obtain ⟨i, u, hu, hbu, hbetter⟩ := hs x hdx (hcost.trans_eq ht)
  exact hcore {i} (Finset.singleton_nonempty _) u hu (by simpa using hbu)
    (by simpa using hbetter)

theorem market_iff (h : Domain D) (hT : 0 < T) :
    EveryMarket I D T ↔ BoxTest D T :=
  ⟨fun hall => (core_iff I h hT).mp (hall.everyCore h.nonneg),
    fun ht => ht.everyMarket h⟩

variable {R : Type} [Fintype R]

/-- All finite families of positive spending caps on project subsets.
Groups may intersect and projects need not be covered. -/
theorem group_caps (S : R → Finset J) (C : R → ℝ) (hC : ∀ r, 0 < C r)
    (T : ℝ) (hT : 0 < T) :
    (EveryMarket I (SetCaps S C) T ↔ ∀ r, min T (∑ j ∈ S r, axisCap S C T j) ≤ C r) ∧
    (EveryCore I (SetCaps S C) T ↔ ∀ r, min T (∑ j ∈ S r, axisCap S C T j) ≤ C r) := by
  obtain ⟨hcl, hcv, h0, hd, ha⟩ := set_geometry S C hC
  have h : Domain (SetCaps S C) := ⟨hcl, hcv, h0, fun _ hx => hx.1, hd, ha⟩
  exact ⟨(market_iff I h hT).trans (formula S C hC T hT),
    (core_iff I h hT).trans (formula S C hC T hT)⟩

end GroupCaps
end

#print axioms GroupCaps.Equilibrium.weakCore
#print axioms GroupCaps.EveryMarket.everyCore
#print axioms GroupCaps.Domain.axis_bound
#print axioms GroupCaps.BoxTest.everyMarket
#print axioms GroupCaps.set_geometry
#print axioms GroupCaps.axisCap
#print axioms GroupCaps.le_axisCap_iff
#print axioms GroupCaps.formula
#print axioms GroupCaps.split_failure
#print axioms GroupCaps.separate
#print axioms GroupCaps.obstruction
#print axioms GroupCaps.singleton_failure
#print axioms GroupCaps.core_iff
#print axioms GroupCaps.market_iff
#print axioms GroupCaps.group_caps
