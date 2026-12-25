import PairGapTrajectory
import PairGapPowers
import Mathlib.Order.Antichain

/-! Conditional stability at exponent 20000. -/
namespace PairGap.Shrink
open Finset
open scoped Classical
noncomputable section
variable {M R C : Type*} (F : Shrink M R C)

def matchings := choices F.overlap F.labels
def covered (g : Finset R) := g.biUnion F.part

/-- Exact form of the quantitative graph hypothesis, after raising to the
20000th power. All quantities are counts on the supplied reduced graph. -/
def GraphEstimate : Prop :=
  2 ^ (F.b + 30000 * F.doubles.card) * F.matchings.card ^ 20000 ≤
    2 ^ (5000 * F.B) * 3 ^ (20000 * F.doubles.card)

theorem coverage {g : Finset R} (h : ∀ x ∈ g, F.PrivateBinary x) :
    (F.covered g).card = 2 * g.card ∧
    (F.men \ F.covered g).card + 2 * (F.labels \ g).card ≤ F.m - 4 * g.card ∧
    4 * g.card ≤ F.m := by
  have sub : g ⊆ F.labels := fun x hx => (h x hx).1
  have hd : (g : Set R).PairwiseDisjoint F.part := by
    intro x hx y hy hne
    exact (h x hx).2.2 y (sub hy) hne
  have count : (F.covered g).card = 2 * g.card := by
    unfold covered
    rw [card_biUnion hd, sum_const_nat (fun x hx => (h x hx).2.1), mul_comm]
  have hm : F.covered g ⊆ F.men := by
    intro u hu
    obtain ⟨x,hx,k⟩ := mem_biUnion.mp hu
    exact F.valid x (sub hx) k
  have main := F.incidence
  unfold B at main
  have := card_le_card sub
  have := card_le_card hm
  rw [card_sdiff_of_subset hm, card_sdiff_of_subset sub]
  omega

variable [PartialOrder R]

def antichains := F.labels.powerset.filter (fun g : Finset R => IsAntichain (· ≤ ·) (g : Set R))

def Chains : Prop :=
  ∀ x ∈ F.labels, ∀ y ∈ F.labels, ∀ u ∈ F.part x, u ∈ F.part y → x ≤ y ∨ y ≤ x

private theorem anti_eq :
    F.antichains = choices (fun x y => x ≤ y ∨ y ≤ x) F.labels := by
  ext g
  rw [antichains, mem_filter, mem_powerset, mem_choices]
  apply and_congr_right
  intro _
  constructor
  · intro ha x hx y hy hne
    exact fun h => h.elim (ha hx hy hne) (ha hy hx hne.symm)
  · intro hi x hx y hy hne h
    exact hi x hx y hy hne (.inl h)

/-- The surviving set is an antichain for the original order. Both the
uncovered men and twice the number of discarded labels fit in the deficit. -/
theorem stability_of_noReturn (nr : F.NoReturn) (chains : F.Chains)
    (estimate : F.GraphEstimate) :
    ∃ g ⊆ F.labels, IsAntichain (· ≤ ·) (g : Set R) ∧
      (∀ x ∈ g, F.PrivateBinary x) ∧
      (F.covered g).card = 2 * g.card ∧
      (F.men \ F.covered g).card + 2 * (F.labels \ g).card ≤ F.m - 4 * g.card ∧
      4 * g.card ≤ F.m ∧
      2 ^ (F.m - 4 * g.card) * F.antichains.card ^ 20000 ≤ 2 ^ (5000 * F.m) := by
  let r : R → R → Prop := fun x y => x ≤ y ∨ y ≤ x
  have sub : F.eligible ⊆ F.labels := filter_subset _ _
  have imp : ∀ x ∈ F.labels, ∀ y ∈ F.labels, F.overlap x y → r x y := by
    rintro x hx y hy ⟨u, h, k⟩
    exact chains x hx y hy u (F.kept x hx h) (F.kept y hy k)
  obtain ⟨g,hg,hi,p,hc,hb⟩ :=
    prune_count r F.overlap imp sub (F.free_eligible nr)
  have priv : ∀ x ∈ g, F.PrivateBinary x := fun _ hx => F.private_eligible nr (hg hx)
  obtain ⟨cv, loss, mass⟩ := F.coverage priv
  refine ⟨g, hg.trans sub, ?_, priv, cv, loss, mass, ?_⟩
  · intro x hx y hy hne h
    exact hi x hx y hy hne (.inl h)
  · rw [F.anti_eq]
    have loss' : F.m - 4 * g.card ≤ F.b + 17 * F.omitted.card + 8 * p := by
      have := F.component_bound nr
      have := F.incidence
      omega
    unfold GraphEstimate matchings at estimate
    unfold r at hb
    have key := stability_power F.incidence (F.double_bound nr) loss' hb estimate
    exact key

theorem stability {W : Type*} (history : F.History W) (chains : F.Chains)
    (estimate : F.GraphEstimate) :
    ∃ g ⊆ F.labels, IsAntichain (· ≤ ·) (g : Set R) ∧
      (∀ x ∈ g, F.PrivateBinary x) ∧
      (F.covered g).card = 2 * g.card ∧
      (F.men \ F.covered g).card + 2 * (F.labels \ g).card ≤ F.m - 4 * g.card ∧
      4 * g.card ≤ F.m ∧
      2 ^ (F.m - 4 * g.card) * F.antichains.card ^ 20000 ≤ 2 ^ (5000 * F.m) :=
  F.stability_of_noReturn (F.noReturn_of_history history) chains estimate
end
end PairGap.Shrink

#print axioms PairGap.Shrink.matchings
#print axioms PairGap.Shrink.covered
#print axioms PairGap.Shrink.GraphEstimate
#print axioms PairGap.Shrink.coverage
#print axioms PairGap.Shrink.antichains
#print axioms PairGap.Shrink.Chains
#print axioms PairGap.Shrink.stability_of_noReturn
#print axioms PairGap.Shrink.stability
