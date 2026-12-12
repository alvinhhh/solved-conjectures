import SpiderMaximum
import SpiderWitness
import SpiderIso

/-!
# Wang's permanent coefficient-sum dominance threshold

The value at one counts connected zero forcing sets. The extremum here is over
actual finite trees. The arms of the comparison spider are indexed by the leaves.
-/

open SimpleGraph
open Multiset hiding count
open scoped Classical

namespace Spider
open Witness

variable {p n : ℕ} {V W : Type} [Fintype V] [Fintype W]
  {T : SimpleGraph V} {U : SimpleGraph W}

def Eligible (T : SimpleGraph V) (n p : ℕ) : Prop :=
  T.IsTree ∧ Nat.card V = n ∧ Nat.card {v : V // T.degree v = 1} = p

def MultiHub (T : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ 3 ≤ T.degree u ∧ 3 ≤ T.degree v

/-- Positive arm lengths, sum n-1 and maximum difference at most one. -/
def Balanced (n : ℕ) (l : Fin p → ℕ) : Prop :=
  Valid n p (lengths l ::ₘ 0) ∧ Bal (lengths l)

theorem balanced_iff (l : Fin p → ℕ) :
    Balanced n l ↔ (∀ i, 0 < l i) ∧ (∑ i, l i) + 1 = n ∧
      ∀ i j, l j ≤ l i + 1 := by
  simp [Balanced, Valid, Pos, Bal, lengths, Finset.sum, and_assoc]

theorem has_balanced (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n) :
    ∃ l : Fin p → ℕ, Balanced n l := by
  obtain ⟨X, hv, hb⟩ := balanced_exists hp hn
  obtain ⟨l, hl⟩ := label_lengths (X := X) (p := p) (by simpa using hv.2.1)
  exact ⟨l, by unfold Balanced; rw [hl]; exact ⟨hv, hb⟩⟩

theorem eligible_spider (hp : 5 ≤ p) {l : Fin p → ℕ} (hl : Balanced n l) :
    Eligible (spiderGraph l) n p := by
  have hs := spider_stats hp hl.1 rfl
  exact ⟨hs.tree, hs.order, hs.leaves⟩

omit [Fintype V] [Fintype W] in
theorem count_iso (e : T ≃g U) : count T = count U := by
  exact Nat.card_congr (e.toEquiv.setCongr.subtypeEquiv fun B => good_iff_iso e (B := B))

theorem Eligible.leaf_count (h : Eligible T n p) :
    Nat.card {v : V // Nat.card (T.neighborSet v) = 1} = p := by
  simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using h.2.2

/-- The graph with two adjacent branch vertices attains the comparison value. -/
theorem tie_comparison (hp : 5 ≤ p) {l : Fin p → ℕ}
    (hl : Balanced (p * H p + 2) l) :
    count (twinGraph p) = count (spiderGraph l) := by
  apply Nat.cast_injective (R := ℚ)
  have ht := (twin_stats hp).sets
  have hs := (spider_stats hp hl.1 rfl).sets
  rw [ht, hs, same_spider hl.1 (tie_spider_ok hp).1 hl.2 (tie_spider_ok hp).2]
  exact tie_count hp (twins_ok hp).2.1

/-- Every maximizer at or beyond the tie has one of the two stated shapes.
The single-stem alternative is available at every such order. -/
theorem graph_maximum (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n)
    {l : Fin p → ℕ} (hl : Balanced n l) (h : Eligible T n p) :
    count T ≤ count (spiderGraph l) ∧
    (count T = count (spiderGraph l) ↔
      Nonempty (T ≃g spiderGraph l) ∨
        (n = p * H p + 2 ∧ Nonempty (T ≃g twinGraph p))) := by
  obtain ⟨P, _, _, bound⟩ := tree_maximum h.1 h.2.1 h.leaf_count hp hn
  obtain ⟨hle, heq⟩ := bound (lengths l) hl.1 hl.2
  have ha := (spider_stats hp hl.1 rfl).sets
  change (count T : ℚ) ≤ F (lengths l) at hle
  refine ⟨Nat.cast_le (α := ℚ) |>.mp (hle.trans_eq ha.symm), ?_⟩
  constructor
  · intro he
    rcases heq.mp ((congrArg (Nat.cast : ℕ → ℚ) he).trans ha) with hG | ⟨ht, hG⟩
    · have hcard : Fintype.card P.S ≤ 2 := by
        rw [← card_G P.d, hG, card_cons, card_zero]
        decide
      obtain ⟨e⟩ := armGraph_iso_of_G_eq P.tree.connected
        (connected_top (V := Unit)) hcard (hG.trans (single_profile l).symm)
      exact .inl ⟨P.iso.trans e⟩
    · have hcard : Fintype.card P.S ≤ 2 := by
        rw [← card_G P.d, hG, ← twin_profile, card_G, Fintype.card_bool]
      obtain ⟨e⟩ := armGraph_iso_of_G_eq P.tree.connected
        (connected_top (V := Bool)) hcard (hG.trans (twin_profile p).symm)
      exact .inr ⟨ht, ⟨P.iso.trans e⟩⟩
  · intro he
    rcases he with hsingle | ht
    · exact count_iso (Classical.choice hsingle)
    · rw [ht.1] at hl
      exact (count_iso (Classical.choice ht.2)).trans (tie_comparison hp hl)

/-- A permanent strict bound against every multi-hub tree, with comparison
trees required to exist and every labelling of balanced lengths allowed. -/
def GraphPermanent (p N : ℕ) : Prop :=
  p + 2 ≤ N ∧ ∀ n, N ≤ n →
    (∃ l : Fin p → ℕ, Balanced n l) ∧
    ∀ l : Fin p → ℕ, Balanced n l →
      ∀ (V : Type) [Fintype V] (T : SimpleGraph V), Eligible T n p →
        MultiHub T → count T < count (spiderGraph l)

theorem strict_after (hp : 5 ≤ p) (hn : p * H p + 3 ≤ n)
    {l : Fin p → ℕ} (hl : Balanced n l) (h : Eligible T n p)
    (hm : MultiHub T) : count T < count (spiderGraph l) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hm
  have ha := (spider_stats hp hl.1 rfl).sets
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [ha]
  exact tree_strict_of_two_branches h.1 h.2.1 h.leaf_count hp hn hxy
    (by simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hx)
    (by simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hy)
    hl.1 hl.2

/-- Conjecture 6.1. The set of permanent cutoffs is exactly this upper interval. -/
theorem wang_61 (hp : 5 ≤ p) (N : ℕ) :
    GraphPermanent p N ↔ p * ((p - 2)^2 / 4) + 3 ≤ N := by
  change GraphPermanent p N ↔ p * H p + 3 ≤ N
  constructor
  · intro h
    by_contra! hN
    obtain ⟨⟨l, hl⟩, strict⟩ := h.2 (p * H p + 2) (by omega)
    obtain ⟨W, _, U, hu⟩ := twoHubs_exists hp
    obtain ⟨u, v, huv, du, dv, _⟩ := hu.hubs
    have hm : MultiHub U := ⟨u, v, huv.ne, by omega, by omega⟩
    have hlt := strict l hl W U ⟨hu.tree, hu.order, hu.leaves⟩ hm
    obtain ⟨e⟩ := hu.arms
    exact hlt.ne ((count_iso e.symm).trans (tie_comparison hp hl))
  · intro h
    have hpH : p ≤ p * H p := Nat.le_mul_of_pos_right p (h_pos hp)
    refine ⟨by omega, fun n hn => ⟨has_balanced hp (by omega), ?_⟩⟩
    intro l hl V iV T ht hm
    exact strict_after hp (h.trans hn) hl ht hm

theorem wang_least (hp : 5 ≤ p) :
    IsLeast {N | GraphPermanent p N} (p * ((p - 2)^2 / 4) + 3) :=
  ⟨(wang_61 hp _).2 le_rfl, fun N h => (wang_61 hp N).1 h⟩

end Spider

#print axioms Spider.balanced_iff
#print axioms Spider.has_balanced
#print axioms Spider.eligible_spider
#print axioms Spider.graph_maximum
#print axioms Spider.strict_after
#print axioms Spider.wang_61
#print axioms Spider.wang_least
