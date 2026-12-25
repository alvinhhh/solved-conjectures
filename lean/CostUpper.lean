/-
Upper bound for the cost of local monotonicity of (Bz^r, PGI^r).
Source problem: Freixas and Kurz, arXiv:1411.0944, Section 6, Conjecture 1.

If `i` dominates `j` in a monotone Boolean game on `n ≥ 3` voters, then
`2 (PGI_j - PGI_i) ≤ (n - 3) (Bz_i - Bz_j)`.
-/
import CostGames
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CostGames

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Counting coalitions through the coalitions avoiding two voters -/

/-- Coalitions with `x` and without `y` satisfying `P` correspond to the coalitions `T`
avoiding both voters such that `T ∪ {x}` satisfies `P`. -/
theorem card_in_notIn (P : Finset α → Prop) [DecidablePred P] {x y : α} (hxy : x ≠ y) :
    (univ.filter fun S : Finset α => (x ∈ S ∧ P S) ∧ ¬ y ∈ S).card =
      (univ.filter fun T : Finset α => x ∉ T ∧ y ∉ T ∧ P (insert x T)).card := by
  refine Finset.card_bij' (fun S _ => S.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    obtain ⟨⟨hx, hP⟩, hy⟩ := hS
    refine ⟨notMem_erase x S, fun h => hy (mem_of_mem_erase h), ?_⟩
    rw [insert_erase hx]
    exact hP
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    obtain ⟨_, hy, hP⟩ := hT
    refine ⟨⟨mem_insert_self x T, hP⟩, fun h => ?_⟩
    rcases mem_insert.1 h with h | h
    · exact hxy h.symm
    · exact hy h
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact insert_erase hS.1.1
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    exact erase_insert hT.1

/-- The coalitions containing both voters cancel in a comparison of `x` with `y`. -/
theorem card_exchange (P : Finset α → Prop) [DecidablePred P] {x y : α} (hxy : x ≠ y) :
    (univ.filter fun S : Finset α => x ∈ S ∧ P S).card +
        (univ.filter fun T : Finset α => x ∉ T ∧ y ∉ T ∧ P (insert y T)).card =
      (univ.filter fun S : Finset α => y ∈ S ∧ P S).card +
        (univ.filter fun T : Finset α => x ∉ T ∧ y ∉ T ∧ P (insert x T)).card := by
  have h1 := card_filter_add_card_filter_not
    (s := univ.filter fun S : Finset α => x ∈ S ∧ P S) (fun S => y ∈ S)
  have h2 := card_filter_add_card_filter_not
    (s := univ.filter fun S : Finset α => y ∈ S ∧ P S) (fun S => x ∈ S)
  rw [filter_filter, filter_filter] at h1 h2
  have h3 := card_in_notIn P hxy
  have h4 := card_in_notIn P hxy.symm
  have h5 : (univ.filter fun S : Finset α => (x ∈ S ∧ P S) ∧ y ∈ S).card =
      (univ.filter fun S : Finset α => (y ∈ S ∧ P S) ∧ x ∈ S).card :=
    congrArg Finset.card (filter_congr fun S _ =>
      ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩⟩)
  have h6 : (univ.filter fun T : Finset α => y ∉ T ∧ x ∉ T ∧ P (insert y T)).card =
      (univ.filter fun T : Finset α => x ∉ T ∧ y ∉ T ∧ P (insert y T)).card :=
    congrArg Finset.card (filter_congr fun S _ =>
      ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩)
  omega

/-! ### The Banzhaf gap -/

/-- `Bz_x` plus the number of winning coalitions is twice the number of winning
coalitions containing `x`. -/
theorem bz_add_card_win (G : Game α) (x : α) :
    bz G x + (univ.filter fun S : Finset α => G.win S = true).card =
      2 * (univ.filter fun S : Finset α => x ∈ S ∧ G.win S = true).card := by
  have h1 := card_filter_add_card_filter_not
    (s := univ.filter fun S : Finset α => x ∈ S ∧ G.win S = true)
    (fun S => G.win (S.erase x) = true)
  have h2 := card_filter_add_card_filter_not
    (s := univ.filter fun S : Finset α => G.win S = true) (fun S => x ∈ S)
  rw [filter_filter, filter_filter] at h1 h2
  have h3 : (univ.filter fun S : Finset α =>
        (x ∈ S ∧ G.win S = true) ∧ G.win (S.erase x) = true).card =
      (univ.filter fun S : Finset α => G.win S = true ∧ ¬ x ∈ S).card := by
    refine Finset.card_bij' (fun S _ => S.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      exact ⟨hS.2, notMem_erase x S⟩
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      refine ⟨⟨mem_insert_self x T, G.mono (subset_insert x T) hT.1⟩, ?_⟩
      rw [erase_insert hT.2]
      exact hT.1
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      exact insert_erase hS.1.1
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      exact erase_insert hT.2
  have h4 : bz G x = (univ.filter fun S : Finset α =>
      (x ∈ S ∧ G.win S = true) ∧ ¬ G.win (S.erase x) = true).card :=
    congrArg Finset.card (filter_congr fun S _ => by
      rw [Bool.not_eq_true, and_assoc]
      exact Iff.rfl)
  have h5 : (univ.filter fun S : Finset α => G.win S = true ∧ x ∈ S).card =
      (univ.filter fun S : Finset α => x ∈ S ∧ G.win S = true).card :=
    congrArg Finset.card (filter_congr fun S _ => and_comm)
  omega

/-- Under dominance the raw Banzhaf gap is twice the number of `d`-sets. -/
theorem bz_eq_add (G : Game α) {i j : α} (hij : i ≠ j) (h : Dominates G i j) :
    bz G i = bz G j + 2 * (dset G i j).card := by
  have h1 := bz_add_card_win G i
  have h2 := bz_add_card_win G j
  have h3 := card_exchange (fun S => G.win S = true) hij
  have h4 := card_filter_add_card_filter_not
    (s := univ.filter fun T : Finset α => i ∉ T ∧ j ∉ T ∧ G.win (insert i T) = true)
    (fun T => G.win (insert j T) = true)
  rw [filter_filter, filter_filter] at h4
  have h5 : (univ.filter fun T : Finset α =>
        (i ∉ T ∧ j ∉ T ∧ G.win (insert i T) = true) ∧ G.win (insert j T) = true).card =
      (univ.filter fun T : Finset α => i ∉ T ∧ j ∉ T ∧ G.win (insert j T) = true).card :=
    congrArg Finset.card (filter_congr fun T _ =>
      ⟨fun q => ⟨q.1.1, q.1.2.1, q.2⟩,
        fun q => ⟨⟨q.1, q.2.1, h T q.1 q.2.1 q.2.2⟩, q.2.2⟩⟩)
  have h6 : (univ.filter fun T : Finset α =>
        (i ∉ T ∧ j ∉ T ∧ G.win (insert i T) = true) ∧ ¬ G.win (insert j T) = true).card =
      (dset G i j).card :=
    congrArg Finset.card (filter_congr fun T _ => by
      rw [Bool.not_eq_true, and_assoc, and_assoc])
  omega

/-! ### The public good index gap -/

/-- Adverse coalitions: `T ∪ {j}` is minimal winning but `T ∪ {i}` is not. -/
def adverse (G : Game α) (i j : α) : Finset (Finset α) :=
  univ.filter fun T => (i ∉ T ∧ j ∉ T ∧ MinWin G (insert j T)) ∧ ¬ MinWin G (insert i T)

/-- Favourable coalitions: `T ∪ {i}` is minimal winning but `T ∪ {j}` is not. -/
def favourable (G : Game α) (i j : α) : Finset (Finset α) :=
  univ.filter fun T => (i ∉ T ∧ j ∉ T ∧ MinWin G (insert i T)) ∧ ¬ MinWin G (insert j T)

theorem pgi_add_favourable (G : Game α) {i j : α} (hij : i ≠ j) :
    pgi G j + (favourable G i j).card = pgi G i + (adverse G i j).card := by
  have h0 := card_exchange (MinWin G) hij
  have h1 := card_filter_add_card_filter_not
    (s := univ.filter fun T : Finset α => i ∉ T ∧ j ∉ T ∧ MinWin G (insert j T))
    (fun T => MinWin G (insert i T))
  have h2 := card_filter_add_card_filter_not
    (s := univ.filter fun T : Finset α => i ∉ T ∧ j ∉ T ∧ MinWin G (insert i T))
    (fun T => MinWin G (insert j T))
  rw [filter_filter, filter_filter] at h1 h2
  have h3 : (univ.filter fun T : Finset α =>
        (i ∉ T ∧ j ∉ T ∧ MinWin G (insert j T)) ∧ MinWin G (insert i T)).card =
      (univ.filter fun T : Finset α =>
        (i ∉ T ∧ j ∉ T ∧ MinWin G (insert i T)) ∧ MinWin G (insert j T)).card :=
    congrArg Finset.card (filter_congr fun T _ =>
      ⟨fun q => ⟨⟨q.1.1, q.1.2.1, q.2⟩, q.1.2.2⟩, fun q => ⟨⟨q.1.1, q.1.2.1, q.2⟩, q.1.2.2⟩⟩)
  unfold pgi favourable adverse
  omega

/-- Every adverse coalition is a `d`-set plus one further voter. -/
theorem adverse_subset (G : Game α) {i j : α} (h : Dominates G i j) :
    adverse G i j ⊆ (dset G i j).biUnion fun S =>
      ((insert i (insert j S))ᶜ).image fun k => insert k S := by
  intro T hT
  unfold adverse at hT
  simp only [mem_filter, mem_univ, true_and] at hT
  obtain ⟨⟨hi, hj, hmin⟩, hnot⟩ := hT
  have hwin : G.win (insert i T) = true := h T hi hj hmin.1
  have hT0 : G.win T = false := by
    have := hmin.2 j (mem_insert_self j T)
    rwa [erase_insert hj] at this
  obtain ⟨k, hk, hkw⟩ : ∃ k ∈ insert i T, G.win ((insert i T).erase k) = true := by
    by_contra hcon
    refine hnot ⟨hwin, fun k hk => ?_⟩
    cases hw : G.win ((insert i T).erase k) with
    | false => rfl
    | true => exact absurd ⟨k, hk, hw⟩ hcon
  have hki : k ≠ i := by
    intro e
    rw [e, erase_insert hi, hT0] at hkw
    exact Bool.false_ne_true hkw
  have hkT : k ∈ T := (mem_insert.1 hk).resolve_left hki
  have hkj : k ≠ j := fun e => hj (e ▸ hkT)
  refine mem_biUnion.2 ⟨T.erase k, ?_, mem_image.2 ⟨k, ?_, insert_erase hkT⟩⟩
  · unfold dset
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun e => hi (mem_of_mem_erase e), fun e => hj (mem_of_mem_erase e), ?_, ?_⟩
    · rw [← erase_insert_of_ne hki.symm]
      exact hkw
    · rw [← erase_insert_of_ne hkj.symm]
      exact hmin.2 k (mem_insert_of_mem hkT)
  · simp only [mem_compl, mem_insert, not_or]
    exact ⟨hki, hkj, notMem_erase k T⟩

/-- A `d`-set `S` has at most `n - 2 - |S|` adverse extensions. -/
theorem adverse_card_le (G : Game α) {i j : α} (hij : i ≠ j) (h : Dominates G i j) :
    (adverse G i j).card ≤ ∑ S ∈ dset G i j, (Fintype.card α - 2 - S.card) := by
  refine (card_le_card (adverse_subset G h)).trans (card_biUnion_le.trans ?_)
  refine sum_le_sum fun S hS => card_image_le.trans ?_
  unfold dset at hS
  simp only [mem_filter, mem_univ, true_and] at hS
  have hi : i ∉ insert j S := fun e => (mem_insert.1 e).elim hij hS.1
  rw [card_compl, card_insert_of_notMem hi, card_insert_of_notMem hS.2.1]
  omega

/-- If the empty coalition is a `d`-set, then it is favourable. -/
theorem empty_dset_subset_favourable (G : Game α) (i j : α) :
    ((dset G i j).filter fun S => S = ∅) ⊆ favourable G i j := by
  intro T hT
  obtain ⟨hT, rfl⟩ := mem_filter.1 hT
  unfold dset at hT
  simp only [mem_filter, mem_univ, true_and] at hT
  obtain ⟨hi, hj, hwi, hwj⟩ := hT
  have h0 : G.win ∅ = false := by
    cases hw : G.win ∅ with
    | false => rfl
    | true =>
      have := G.mono (empty_subset (insert j ∅)) hw
      rw [hwj] at this
      exact this.symm
  unfold favourable
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨⟨hi, hj, hwi, fun k hk => ?_⟩, fun hm => ?_⟩
  · have hki : k = i := (mem_insert.1 hk).resolve_right (notMem_empty k)
    rw [hki, erase_insert hi]
    exact h0
  · have := hm.1
    rw [hwj] at this
    exact Bool.false_ne_true this

/-! ### The upper bound -/

/-- Refined bound: `PGI_j - PGI_i ≤ ∑_{S ∈ D} (n - 2 - |S|) - [∅ ∈ D]`. -/
theorem pgi_refined (G : Game α) {i j : α} (hij : i ≠ j) (h : Dominates G i j) :
    pgi G j + ((dset G i j).filter fun S => S = ∅).card ≤
      pgi G i + ∑ S ∈ dset G i j, (Fintype.card α - 2 - S.card) := by
  have h1 := pgi_add_favourable G hij
  have h2 := adverse_card_le G hij h
  have h3 := card_le_card (empty_dset_subset_favourable G i j)
  omega

/-- `PGI_j - PGI_i ≤ (n - 3) d`, where `d` is the number of `d`-sets. -/
theorem pgi_le_dset (G : Game α) {i j : α} (hn : 3 ≤ Fintype.card α) (hij : i ≠ j)
    (h : Dominates G i j) :
    pgi G j ≤ pgi G i + (dset G i j).card * (Fintype.card α - 3) := by
  have h1 := pgi_refined G hij h
  have h2 : ∑ S ∈ dset G i j, (Fintype.card α - 2 - S.card) ≤
      ∑ S ∈ dset G i j, ((Fintype.card α - 3) + if S = ∅ then 1 else 0) := by
    refine sum_le_sum fun S _ => ?_
    by_cases hS : S = ∅
    · rw [ite_eq_left hS]
      omega
    · rw [ite_eq_right hS]
      have : 0 < S.card := card_pos.2 (nonempty_iff_ne_empty.2 hS)
      omega
  have h3 : ∑ _S ∈ dset G i j, (Fintype.card α - 3) =
      (dset G i j).card * (Fintype.card α - 3) := sum_const_nat fun _ _ => rfl
  rw [sum_add_distrib, h3, ← card_filter] at h2
  omega

/-- **Upper bound for Conjecture 1.** If `i` dominates `j ≠ i` in a monotone Boolean game
on `n ≥ 3` voters, then `2 (PGI_j - PGI_i) ≤ (n - 3) (Bz_i - Bz_j)`. -/
theorem cost_upper (G : Game α) {i j : α} (hn : 3 ≤ Fintype.card α) (hij : i ≠ j)
    (h : Dominates G i j) :
    2 * ((pgi G j : ℤ) - (pgi G i : ℤ)) ≤
      ((Fintype.card α : ℤ) - 3) * ((bz G i : ℤ) - (bz G j : ℤ)) := by
  have h1 := pgi_le_dset G hn hij h
  have h2 := bz_eq_add G hij h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hm' : Fintype.card α - 3 = m := by omega
  rw [hm'] at h1
  have h1' : (pgi G j : ℤ) ≤ (pgi G i : ℤ) + ((dset G i j).card : ℤ) * (m : ℤ) := by
    exact_mod_cast h1
  have h2' : (bz G i : ℤ) = (bz G j : ℤ) + 2 * ((dset G i j).card : ℤ) := by
    exact_mod_cast h2
  have h3 : (Fintype.card α : ℤ) = 3 + (m : ℤ) := by exact_mod_cast hm
  have h4 : ((Fintype.card α : ℤ) - 3) * ((bz G i : ℤ) - (bz G j : ℤ)) =
      2 * (((dset G i j).card : ℤ) * (m : ℤ)) := by
    rw [h2', h3]
    ring
  rw [h4]
  linarith

/-- The upper bound for a weighted game `[q; w]` and voters with `w j ≤ w i`. -/
theorem weighted_cost_upper (q : ℕ) (w : α → ℕ) {i j : α} (hn : 3 ≤ Fintype.card α)
    (hij : i ≠ j) (hw : w j ≤ w i) :
    2 * ((pgi (weighted q w) j : ℤ) - (pgi (weighted q w) i : ℤ)) ≤
      ((Fintype.card α : ℤ) - 3) *
        ((bz (weighted q w) i : ℤ) - (bz (weighted q w) j : ℤ)) :=
  cost_upper (weighted q w) hn hij (weighted_dominates q w hw)

end CostGames

#print axioms CostGames.card_in_notIn
#print axioms CostGames.card_exchange
#print axioms CostGames.bz_add_card_win
#print axioms CostGames.bz_eq_add
#print axioms CostGames.adverse
#print axioms CostGames.favourable
#print axioms CostGames.pgi_add_favourable
#print axioms CostGames.adverse_subset
#print axioms CostGames.adverse_card_le
#print axioms CostGames.empty_dset_subset_favourable
#print axioms CostGames.pgi_refined
#print axioms CostGames.pgi_le_dset
#print axioms CostGames.cost_upper
#print axioms CostGames.weighted_cost_upper
