/-
Lower-bound witness for the cost of local monotonicity of (Bz^r, PGI^r).
Source: Freixas and Kurz, arXiv:1411.0944, Lemma 8 and Conjecture 1.

For every `n ≥ 3` the weighted game `[2; 2, 1, …, 1]` on `Fin n` has voters
`i = 0`, `j = 1` with `w i > w j`, `Bz i = Bz j + 2` and `PGI j = PGI i + (n - 3)`.

Winning means: the heavy voter is present, or at least two voters are present.
* swings of the heavy voter `a`: the `n` coalitions `{a, k}` (`k = a` gives `{a}`);
* swings of a light voter `b`: the `n - 2` coalitions `{b, k}`, `k ∉ {a, b}`;
* minimal winning coalitions through `a`: only `{a}`;
* minimal winning coalitions through `b`: the `n - 2` coalitions `{b, k}`, `k ∉ {a, b}`.
-/
import CostGames
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CostGames

open Finset

/-- Weights of `[2; 2, 1, …, 1]`: the voter `a` has weight 2, every other voter weight 1. -/
def lw {α : Type*} [DecidableEq α] (a k : α) : ℕ := if k = a then 2 else 1

theorem lw_self {α : Type*} [DecidableEq α] (a : α) : lw a a = 2 := by
  simp [lw]

theorem lw_ne {α : Type*} [DecidableEq α] {a k : α} (h : k ≠ a) : lw a k = 1 := by
  simp [lw, h]

theorem lw_sum_of_notMem {α : Type*} [DecidableEq α] {a : α} {S : Finset α} (h : a ∉ S) :
    ∑ k ∈ S, lw a k = S.card := by
  have h1 : ∀ k ∈ S, lw a k = 1 := by
    intro k hk
    exact lw_ne fun hka => h (by rw [← hka]; exact hk)
  rw [Finset.sum_const_nat h1, Nat.mul_one]

theorem lw_sum_of_mem {α : Type*} [DecidableEq α] {a : α} {S : Finset α} (h : a ∈ S) :
    ∑ k ∈ S, lw a k = S.card + 1 := by
  have h1 : a ∉ S.erase a := fun h' => (Finset.mem_erase.1 h').1 rfl
  have h2 : ∑ k ∈ insert a (S.erase a), lw a k = lw a a + ∑ k ∈ S.erase a, lw a k :=
    Finset.sum_insert h1
  rw [Finset.insert_erase h, lw_sum_of_notMem h1, lw_self a, Finset.card_erase_of_mem h] at h2
  have h3 : 0 < S.card := Finset.card_pos.2 ⟨a, h⟩
  omega

/-- A coalition wins in `[2; 2, 1, …, 1]` iff it contains the heavy voter or has two members. -/
theorem lw_win {α : Type*} [DecidableEq α] (a : α) (S : Finset α) :
    (weighted 2 (lw a)).win S = true ↔ a ∈ S ∨ 2 ≤ S.card := by
  rw [weighted_win]
  by_cases h : a ∈ S
  · rw [lw_sum_of_mem h]
    have hc : 0 < S.card := Finset.card_pos.2 ⟨a, h⟩
    constructor
    · intro _
      exact Or.inl h
    · intro _
      omega
  · rw [lw_sum_of_notMem h]
    constructor
    · intro h2
      exact Or.inr h2
    · rintro (h1 | h2)
      · exact absurd h1 h
      · exact h2

theorem lw_lose {α : Type*} [DecidableEq α] (a : α) (S : Finset α) :
    (weighted 2 (lw a)).win S = false ↔ a ∉ S ∧ S.card ≤ 1 := by
  constructor
  · intro hf
    have hn : ¬(a ∈ S ∨ 2 ≤ S.card) := fun h =>
      Bool.false_ne_true (hf.symm.trans ((lw_win a S).2 h))
    have h2 : S.card ≤ 1 := by
      by_cases hc : 2 ≤ S.card
      · exact absurd (Or.inr hc) hn
      · omega
    exact ⟨fun ha => hn (Or.inl ha), h2⟩
  · rintro ⟨h1, h2⟩
    cases hw : (weighted 2 (lw a)).win S with
    | false => rfl
    | true =>
      rcases (lw_win a S).1 hw with h | h
      · exact absurd h h1
      · omega

theorem lw_simple {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Simple (weighted 2 (lw a)) :=
  ⟨(lw_lose a ∅).2 ⟨Finset.notMem_empty a, by simp⟩,
    (lw_win a univ).2 (Or.inl (Finset.mem_univ a))⟩

/-- `k ↦ {a, k}` is injective (with `{a, a} = {a}`). -/
theorem lw_pair_inj {α : Type*} [DecidableEq α] (a : α) :
    Function.Injective fun k : α => ({a, k} : Finset α) := by
  intro k k' h
  have h' : ({a, k} : Finset α) = {a, k'} := h
  have hk : k ∈ ({a, k'} : Finset α) := by
    rw [← h']
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
  have hk' : k' ∈ ({a, k} : Finset α) := by
    rw [h']
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k')
  rw [Finset.mem_insert, Finset.mem_singleton] at hk hk'
  rcases hk with hk | hk
  · rcases hk' with hk' | hk'
    · exact hk.trans hk'.symm
    · exact hk'.symm
  · exact hk

/-- Counting a family of coalitions enumerated injectively by a finite index set. -/
theorem lw_card_filter {β γ : Type*} [Fintype β] [DecidableEq β] (p : β → Prop)
    [DecidablePred p] (D : Finset γ) (f : γ → β) (hf : Function.Injective f)
    (h : ∀ S, p S ↔ ∃ k ∈ D, f k = S) : (univ.filter p).card = D.card := by
  have e : univ.filter p = D.image f := by
    ext S
    constructor
    · intro hS
      exact Finset.mem_image.2 ((h S).1 (Finset.mem_filter.1 hS).2)
    · intro hS
      exact Finset.mem_filter.2 ⟨Finset.mem_univ S, (h S).2 (Finset.mem_image.1 hS)⟩
  exact (congrArg Finset.card e).trans (Finset.card_image_of_injective D hf)

/-- The swings of the heavy voter `a` are exactly the coalitions `{a, k}`. -/
theorem lw_swing_self_iff {α : Type*} [Fintype α] [DecidableEq α] (a : α) (S : Finset α) :
    Swing (weighted 2 (lw a)) a S ↔ ∃ k ∈ (univ : Finset α), ({a, k} : Finset α) = S := by
  constructor
  · rintro ⟨haS, -, hl⟩
    have hc : (S.erase a).card ≤ 1 := ((lw_lose a _).1 hl).2
    have h01 : (S.erase a).card = 0 ∨ (S.erase a).card = 1 := by omega
    rcases h01 with h0 | h1
    · refine ⟨a, Finset.mem_univ a, ?_⟩
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self a)]
      refine (Finset.eq_singleton_iff_unique_mem.2 ⟨haS, fun x hx => ?_⟩).symm
      by_cases hxa : x = a
      · exact hxa
      · have hx' : x ∈ S.erase a := Finset.mem_erase.2 ⟨hxa, hx⟩
        rw [Finset.card_eq_zero.1 h0] at hx'
        exact absurd hx' (Finset.notMem_empty x)
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
      have hS : insert a (S.erase a) = S := Finset.insert_erase haS
      rw [hk] at hS
      exact ⟨k, Finset.mem_univ k, hS⟩
  · rintro ⟨k, -, rfl⟩
    have ha : a ∈ ({a, k} : Finset α) := Finset.mem_insert_self a {k}
    have h2 : ({a, k} : Finset α).card ≤ 2 := by
      have h3 := Finset.card_insert_le a ({k} : Finset α)
      rw [Finset.card_singleton] at h3
      omega
    have he : (({a, k} : Finset α).erase a).card = ({a, k} : Finset α).card - 1 :=
      Finset.card_erase_of_mem ha
    exact ⟨ha, (lw_win a _).2 (Or.inl ha), (lw_lose a _).2
      ⟨fun h => (Finset.mem_erase.1 h).1 rfl, by omega⟩⟩

/-- For light voters `b ≠ k`, the pair `{b, k}` is minimal winning. -/
theorem lw_minWin_pair {α : Type*} [DecidableEq α] {a b k : α} (hab : a ≠ b) (hka : k ≠ a)
    (hkb : k ≠ b) : b ∈ ({b, k} : Finset α) ∧ MinWin (weighted 2 (lw a)) {b, k} := by
  have hb : b ∈ ({b, k} : Finset α) := Finset.mem_insert_self b {k}
  have hc : ({b, k} : Finset α).card = 2 := Finset.card_pair (Ne.symm hkb)
  have ha : a ∉ ({b, k} : Finset α) := by
    intro h
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hab h
    · exact hka h.symm
  refine ⟨hb, (lw_win a _).2 (Or.inr (Nat.le_of_eq hc.symm)), fun x hx => (lw_lose a _).2
    ⟨fun h => ha (Finset.mem_erase.1 h).2, ?_⟩⟩
  have he : (({b, k} : Finset α).erase x).card = ({b, k} : Finset α).card - 1 :=
    Finset.card_erase_of_mem hx
  omega

/-- The swings of a light voter `b` are exactly the pairs `{b, k}` with `k ∉ {a, b}`. -/
theorem lw_swing_other_iff {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (S : Finset α) :
    Swing (weighted 2 (lw a)) b S ↔
      ∃ k ∈ ((univ : Finset α).erase a).erase b, ({b, k} : Finset α) = S := by
  constructor
  · rintro ⟨hbS, hw, hl⟩
    obtain ⟨haE, hc⟩ := (lw_lose a _).1 hl
    have haS : a ∉ S := fun h => haE (Finset.mem_erase.2 ⟨hab, h⟩)
    have h2 : 2 ≤ S.card := by
      rcases (lw_win a S).1 hw with h | h
      · exact absurd h haS
      · exact h
    have he : (S.erase b).card = S.card - 1 := Finset.card_erase_of_mem hbS
    have h1 : (S.erase b).card = 1 := by omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
    have hkE : k ∈ S.erase b := by
      rw [hk]
      exact Finset.mem_singleton_self k
    obtain ⟨hkb, hkS⟩ := Finset.mem_erase.1 hkE
    have hka : k ≠ a := fun hka => haS (by rw [← hka]; exact hkS)
    have hS : insert b (S.erase b) = S := Finset.insert_erase hbS
    rw [hk] at hS
    exact ⟨k, Finset.mem_erase.2 ⟨hkb, Finset.mem_erase.2 ⟨hka, Finset.mem_univ k⟩⟩, hS⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hkb, hk'⟩ := Finset.mem_erase.1 hk
    obtain ⟨hb, hw, hm⟩ := lw_minWin_pair hab (Finset.mem_erase.1 hk').1 hkb
    exact ⟨hb, hw, hm b hb⟩

/-- The only minimal winning coalition through the heavy voter `a` is `{a}`. -/
theorem lw_minWin_self_iff {α : Type*} [DecidableEq α] (a : α) (S : Finset α) :
    (a ∈ S ∧ MinWin (weighted 2 (lw a)) S) ↔ S = {a} := by
  constructor
  · rintro ⟨haS, -, hm⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨haS, fun x hx => ?_⟩
    by_cases hxa : x = a
    · exact hxa
    · exact absurd (Finset.mem_erase.2 ⟨Ne.symm hxa, haS⟩) ((lw_lose a _).1 (hm x hx)).1
  · rintro rfl
    refine ⟨Finset.mem_singleton_self a,
      (lw_win a _).2 (Or.inl (Finset.mem_singleton_self a)),
      fun x hx => (lw_lose a _).2 ⟨fun h => ?_, ?_⟩⟩
    · exact (Finset.mem_erase.1 h).1 (Finset.mem_singleton.1 hx).symm
    · have h1 : (({a} : Finset α).erase x).card ≤ ({a} : Finset α).card :=
        Finset.card_erase_le
      rw [Finset.card_singleton] at h1
      exact h1

/-- Minimal winning coalitions through a light voter `b`: the pairs `{b, k}`, `k ∉ {a, b}`. -/
theorem lw_minWin_other_iff {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (S : Finset α) :
    (b ∈ S ∧ MinWin (weighted 2 (lw a)) S) ↔
      ∃ k ∈ ((univ : Finset α).erase a).erase b, ({b, k} : Finset α) = S := by
  constructor
  · rintro ⟨hbS, hw, hm⟩
    exact (lw_swing_other_iff hab S).1 ⟨hbS, hw, hm b hbS⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hkb, hk'⟩ := Finset.mem_erase.1 hk
    exact lw_minWin_pair hab (Finset.mem_erase.1 hk').1 hkb

theorem lw_card_erase_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (((univ : Finset α).erase a).erase b).card = Fintype.card α - 2 := by
  have hb : b ∈ (univ : Finset α).erase a :=
    Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  have h1 : ((univ : Finset α).erase a).card = (univ : Finset α).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ a)
  have h2 : (((univ : Finset α).erase a).erase b).card = ((univ : Finset α).erase a).card - 1 :=
    Finset.card_erase_of_mem hb
  have h3 : (univ : Finset α).card = Fintype.card α := Finset.card_univ
  omega

/-- The heavy voter has `n` swings. -/
theorem lw_bz_self {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    bz (weighted 2 (lw a)) a = Fintype.card α := by
  unfold bz
  exact (lw_card_filter (fun S : Finset α => Swing (weighted 2 (lw a)) a S)
    (univ : Finset α)
    (fun k : α => ({a, k} : Finset α)) (lw_pair_inj a) (lw_swing_self_iff a)).trans
    Finset.card_univ

/-- A light voter has `n - 2` swings. -/
theorem lw_bz_other {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    bz (weighted 2 (lw a)) b = Fintype.card α - 2 := by
  unfold bz
  exact (lw_card_filter (fun S : Finset α => Swing (weighted 2 (lw a)) b S)
    (((univ : Finset α).erase a).erase b) (fun k : α => ({b, k} : Finset α)) (lw_pair_inj b)
    (lw_swing_other_iff hab)).trans (lw_card_erase_two hab)

/-- The heavy voter lies in exactly one minimal winning coalition. -/
theorem lw_pgi_self {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    pgi (weighted 2 (lw a)) a = 1 := by
  have e : (univ.filter fun S : Finset α => a ∈ S ∧ MinWin (weighted 2 (lw a)) S)
      = {({a} : Finset α)} := by
    ext S
    constructor
    · intro hS
      exact Finset.mem_singleton.2 ((lw_minWin_self_iff a S).1 (Finset.mem_filter.1 hS).2)
    · intro hS
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ S, (lw_minWin_self_iff a S).2 (Finset.mem_singleton.1 hS)⟩
  unfold pgi
  exact (congrArg Finset.card e).trans (Finset.card_singleton _)

/-- A light voter lies in exactly `n - 2` minimal winning coalitions. -/
theorem lw_pgi_other {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    pgi (weighted 2 (lw a)) b = Fintype.card α - 2 := by
  unfold pgi
  exact (lw_card_filter (fun S : Finset α => b ∈ S ∧ MinWin (weighted 2 (lw a)) S)
    (((univ : Finset α).erase a).erase b) (fun k : α => ({b, k} : Finset α)) (lw_pair_inj b)
    (lw_minWin_other_iff hab)).trans (lw_card_erase_two hab)

/-- **Lower-bound witness** (Freixas–Kurz, arXiv:1411.0944, Lemma 8 / Conjecture 1).
For every `n ≥ 3` the weighted simple game `[2; 2, 1, …, 1]` on `Fin n` has voters `i`, `j`
with `w i > w j`, `Bz i = Bz j + 2` and `PGI j = PGI i + (n - 3)`. -/
theorem cost_lower_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ (q : ℕ) (w : Fin n → ℕ) (i j : Fin n),
      Simple (weighted q w) ∧ w j < w i ∧
      bz (weighted q w) i = bz (weighted q w) j + 2 ∧
      pgi (weighted q w) j = pgi (weighted q w) i + (n - 3) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hab : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hA : bz (weighted 2 (lw (⟨0, h0⟩ : Fin n))) ⟨0, h0⟩ = n :=
    (lw_bz_self (⟨0, h0⟩ : Fin n)).trans (Fintype.card_fin n)
  have hB : bz (weighted 2 (lw (⟨0, h0⟩ : Fin n))) ⟨1, h1⟩ = n - 2 :=
    (lw_bz_other hab).trans (congrArg (fun m : ℕ => m - 2) (Fintype.card_fin n))
  have hC : pgi (weighted 2 (lw (⟨0, h0⟩ : Fin n))) ⟨0, h0⟩ = 1 :=
    lw_pgi_self (⟨0, h0⟩ : Fin n)
  have hD : pgi (weighted 2 (lw (⟨0, h0⟩ : Fin n))) ⟨1, h1⟩ = n - 2 :=
    (lw_pgi_other hab).trans (congrArg (fun m : ℕ => m - 2) (Fintype.card_fin n))
  have hw : lw (⟨0, h0⟩ : Fin n) ⟨1, h1⟩ < lw (⟨0, h0⟩ : Fin n) ⟨0, h0⟩ :=
    lt_of_eq_of_lt (lw_ne hab.symm)
      (lt_of_lt_of_eq (by decide : (1 : ℕ) < 2) (lw_self (⟨0, h0⟩ : Fin n)).symm)
  refine ⟨2, lw (⟨0, h0⟩ : Fin n), ⟨0, h0⟩, ⟨1, h1⟩, lw_simple _, hw, ?_, ?_⟩
  · rw [hA, hB]
    omega
  · rw [hC, hD]
    omega

end CostGames

#print axioms CostGames.lw
#print axioms CostGames.lw_self
#print axioms CostGames.lw_ne
#print axioms CostGames.lw_sum_of_notMem
#print axioms CostGames.lw_sum_of_mem
#print axioms CostGames.lw_win
#print axioms CostGames.lw_lose
#print axioms CostGames.lw_simple
#print axioms CostGames.lw_pair_inj
#print axioms CostGames.lw_card_filter
#print axioms CostGames.lw_swing_self_iff
#print axioms CostGames.lw_minWin_pair
#print axioms CostGames.lw_swing_other_iff
#print axioms CostGames.lw_minWin_self_iff
#print axioms CostGames.lw_minWin_other_iff
#print axioms CostGames.lw_card_erase_two
#print axioms CostGames.lw_bz_self
#print axioms CostGames.lw_bz_other
#print axioms CostGames.lw_pgi_self
#print axioms CostGames.lw_pgi_other
#print axioms CostGames.cost_lower_witness
