import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Choose

section

namespace TradeRank

open Finset

/-- Distinct positions separated by marks have distinct counts of earlier marks. -/
private theorem card_le_of_separated (S M : Finset ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ m ∈ M, a ≤ m → m < b → False) → False) :
    S.card ≤ M.card + 1 := by
  let before (i : ℕ) := M.filter (fun m => m < i)
  have strict : ∀ a ∈ S, ∀ b ∈ S, a < b → (before a).card < (before b).card := by
    intro a ha b hb hab
    apply card_lt_card
    refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
    · intro m hm
      obtain ⟨hmM, hma⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hmM, hma.trans hab⟩
    · intro hsub
      apply h a ha b hb hab
      intro m hm ham hmb
      exact (not_lt_of_ge ham) (mem_filter.mp (hsub (mem_filter.mpr ⟨hm, hmb⟩))).2
  calc
    S.card ≤ (range (M.card + 1)).card := by
      apply card_le_card_of_injOn (fun i => (before i).card)
      · intro i _
        exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le M (fun m => m < i)))
      · intro a ha b hb heq
        rcases lt_trichotomy a b with hab | hab | hba
        · exact ((strict a ha b hb hab).ne heq).elim
        · exact hab
        · exact ((strict b hb a ha hba).ne heq.symm).elim
    _ = M.card + 1 := card_range _

/-- Excluding two strictly separated unmarked intervals bounds the interior positions. -/
theorem interior_card_le (I M : Finset ℕ)
    (h : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, a < b → b < c → c < d →
      (∀ m ∈ M, a ≤ m → m < b → False) → (∀ m ∈ M, c ≤ m → m < d → False) → False) :
    I.card ≤ M.card + 3 := by
  classical
  let F := I.filter (fun a => ∃ b ∈ I, a < b ∧ ∀ m ∈ M, a ≤ m → m < b → False)
  have hrest : (I \ F).card ≤ M.card + 1 := by
    apply card_le_of_separated
    intro a ha b hb hab hfree
    exact (mem_sdiff.mp ha).2
      (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, hab, hfree⟩)
  have hF : F.card ≤ 2 := by
    rcases F.eq_empty_or_nonempty with h0 | hne
    · rw [h0, card_empty]
      exact Nat.zero_le _
    let a := F.min' hne
    let c := F.max' hne
    have ha : a ∈ F := F.min'_mem hne
    have hc : c ∈ F := F.max'_mem hne
    obtain ⟨haI, b, hbI, hab, habFree⟩ := mem_filter.mp ha
    obtain ⟨hcI, d, hdI, hcd, hcdFree⟩ := mem_filter.mp hc
    suffices F ⊆ ({a, c} : Finset ℕ) from (card_le_card this).trans card_le_two
    intro k hk
    by_cases hka : k = a
    · exact mem_insert.mpr (Or.inl hka)
    by_cases hkc : k = c
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hkc))
    have hak : a < k := lt_of_le_of_ne (F.min'_le k hk) (Ne.symm hka)
    have hkc' : k < c := lt_of_le_of_ne (F.le_max' k hk) hkc
    -- Shorten the first interval if its original endpoint reaches the last start.
    have hmin : min b k ∈ I := by
      rcases le_total b k with hbk | hkb
      · rw [min_eq_left hbk]
        exact hbI
      · rw [min_eq_right hkb]
        exact (mem_filter.mp hk).1
    exact (h a haI (min b k) hmin c hcI d hdI (lt_min hab hak)
      (lt_of_le_of_lt (min_le_right _ _) hkc') hcd
      (fun m hm ham hmk => habFree m hm ham (lt_of_lt_of_le hmk (min_le_left _ _)))
      hcdFree).elim
  have htotal : I.card ≤ (I \ F).card + F.card := card_le_card_sdiff_add_card
  omega

/-- Charge marked disappearances to the intersection and separate the remaining
positions after the first unmarked one using the second set of marks. -/
theorem disappearance_card_le (D P Q : Finset ℕ)
    (hgap : ∀ i ∈ D, i + 1 ∉ D)
    (h : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a + 1 < b → b + 1 < c → a ∉ P →
      (∀ m ∈ Q, b + 1 ≤ m → m < c → False) → False) :
    D.card ≤ (D ∩ P).card + Q.card + 2 := by
  have gap : ∀ i ∈ D, ∀ j ∈ D, i < j → i + 1 < j := by
    intro i hi j hj hij
    apply lt_of_le_of_ne (Nat.succ_le_of_lt hij)
    intro heq
    exact hgap i hi (by change i.succ ∈ D; rwa [heq])
  let E := D \ P
  have htotal : E.card + (D ∩ P).card = D.card := card_sdiff_add_card_inter D P
  have hE : E.card ≤ Q.card + 2 := by
    rcases E.eq_empty_or_nonempty with h0 | hne
    · rw [h0, card_empty]
      exact Nat.zero_le _
    let a := E.min' hne
    have ha : a ∈ E := E.min'_mem hne
    obtain ⟨haD, haP⟩ := mem_sdiff.mp ha
    have htail : (E.erase a).card ≤ Q.card + 1 := by
      apply card_le_of_separated
      intro b hb c hc hbc hfree
      obtain ⟨hba, hbE⟩ := mem_erase.mp hb
      have hbD : b ∈ D := (mem_sdiff.mp hbE).1
      have hcD : c ∈ D := (mem_sdiff.mp (mem_erase.mp hc).2).1
      have hab : a < b := lt_of_le_of_ne (E.min'_le b hbE) (Ne.symm hba)
      exact h a haD b hbD c hcD (gap a haD b hbD hab) (gap b hbD c hcD hbc) haP
        (fun m hm hbm hmc => hfree m hm (Nat.le_of_succ_le hbm) hmc)
    have hcard := card_erase_add_one ha
    omega
  omega

end TradeRank

end

section

/-!
# Invariant two-trades of complete games in omission coordinates

Types are numbered from 0 through t-1. Increasing an omission in an earlier
type makes the coalition weaker. The rows are the shift-minimal winners.
-/

namespace RowTradeTest

open Finset

abbrev Profile := ℕ → ℤ

def prefixSum (x : Profile) (j : ℕ) : ℤ := ∑ i ∈ range (j+1), x i

def Feasible (t : ℕ) (n x : Profile) : Prop :=
  ∀ i < t, 0 ≤ x i ∧ x i ≤ n i

structure Game (r t : ℕ) where
  cap : Profile
  row : Fin r → Profile
  positive : ∀ i < t, 0 < cap i
  legal : ∀ q, Feasible t cap (row q)
  antichain : ∀ p q, p ≠ q → ∃ i < t, prefixSum (row q) i < prefixSum (row p) i
  boundary : ∀ i, i+1 < t → ∃ q, row q i < cap i ∧ 0 < row q (i+1)

namespace Game

variable {r t : ℕ} (G : Game r t)

def Loses (x : Profile) : Prop :=
  ∀ q, ∃ j < t, prefixSum (G.row q) j < prefixSum x j

def Robust : Prop :=
  ∀ (q p : Fin r) (x y : Profile),
  Feasible t G.cap x → Feasible t G.cap y → G.Loses x → G.Loses y →
  (∀ i < t, x i + y i = G.row q i + G.row p i) → False

def Marks (q : Fin r) (M : Finset ℕ) : Prop :=
  ∀ p, p ≠ q → ∃ i ∈ M, i < t ∧ prefixSum (G.row p) i < prefixSum (G.row q) i

theorem choose_marks (q : Fin r) :
    ∃ M : Finset ℕ, G.Marks q M ∧ M.card + 1 ≤ r := by
  classical
  choose! f hf using G.antichain q
  refine ⟨(univ.erase q).image f,?_,?_⟩
  · intro p hp
    exact ⟨f p, mem_image.mpr ⟨p, mem_erase.mpr ⟨hp, mem_univ _⟩, rfl⟩, hf p hp.symm⟩
  · exact (Nat.add_le_add_right card_image_le 1).trans
      (by rw [card_erase_add_one (mem_univ q), card_univ, Fintype.card_fin])

theorem loses_of_marked {q : Fin r} {M : Finset ℕ} (hm : G.Marks q M)
    (x : Profile) (h : ∀ i ∈ M, prefixSum (G.row q) i ≤ prefixSum x i)
    (hx : ∃ j < t, prefixSum (G.row q) j < prefixSum x j) : G.Loses x := by
  intro p
  by_cases hp : p = q
  · exact hp.symm ▸ hx
  obtain ⟨i, hi, hit, hq⟩ := hm p hp
  exact ⟨i,hit,hq.trans_le (h i hi)⟩

private def move (x : Profile) (a b c d i : ℕ) : ℤ :=
  x i + (if a = i then 1 else 0) - (if b = i then 1 else 0)
      - (if c = i then 1 else 0) + (if d = i then 1 else 0)

private theorem prefix_move (x : Profile) (a b c d j : ℕ) :
    prefixSum (move x a b c d) j =
      prefixSum x j + (if a ≤ j then 1 else 0) - (if b ≤ j then 1 else 0)
        - (if c ≤ j then 1 else 0) + (if d ≤ j then 1 else 0) := by
  simp [prefixSum,move,sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq,
    Nat.lt_succ_iff]

/-- One elementary perturbation gives both the interior and the disappearance tests. -/
theorem obstruct {q p : Fin r} {M N : Finset ℕ}
    (hr : G.Robust) (hm : G.Marks q M) (hn : G.Marks p N)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hdt : d < t)
    (ha : G.row q a < G.cap a ∧ 0 < G.row p a)
    (hb : 0 < G.row q b ∧ G.row p b < G.cap b)
    (hc : 0 < G.row q c ∧ G.row p c < G.cap c)
    (hd : G.row q d < G.cap d ∧ 0 < G.row p d)
    (hleft : ∀ j ∈ N, a ≤ j → j < b → False)
    (hright : ∀ j ∈ M, c ≤ j → j < d → False) : False := by
  apply hr q p (move (G.row q) a b c d) (move (G.row p) b a d c)
  · intro i hi
    have h := G.legal q i hi
    unfold move
    split_ifs <;> subst_vars <;> omega
  · intro i hi
    have h := G.legal p i hi
    unfold move
    split_ifs <;> subst_vars <;> omega
  · apply G.loses_of_marked hm
    · intro j hj
      have ht : ¬(c ≤ j ∧ j < d) := fun h => hright j hj h.1 h.2
      rw [prefix_move]
      split_ifs <;> omega
    · refine ⟨a,by omega,?_⟩
      rw [prefix_move]
      split_ifs <;> omega
  · apply G.loses_of_marked hn
    · intro j hj
      have ht : ¬(a ≤ j ∧ j < b) := fun h => hleft j hj h.1 h.2
      rw [prefix_move]
      split_ifs <;> omega
    · refine ⟨c,by omega,?_⟩
      rw [prefix_move]
      split_ifs <;> omega
  · intro i _
    unfold move
    omega

end Game

end RowTradeTest

end
