import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import RoomProbeModel

/-!
# Counting lemmas

The free pair count, the count of agents with a nonforward partner, and the arithmetic
bounding the number of rows above the cap.
-/

namespace RoomProbe

/-- Free pair counting.  If every member of `S` excludes at most `d` members of `S` and
`S` has more than `2 * d + 1` members, two distinct members exclude each other in neither
direction. -/
theorem exists_free_pair {α : Type} [DecidableEq α] (S : Finset α) (E : α → α → Prop)
    [∀ a b, Decidable (E a b)] (d : Nat)
    (hout : ∀ u ∈ S, (S.filter (fun v => E u v)).card ≤ d) (hS : 2 * d + 1 < S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ E u v ∧ ¬ E v u := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := E) (s := S) (t := S)
  have hle : ∑ v ∈ S, (S.bipartiteBelow E v).card ≤ ∑ _v ∈ S, d := by
    rw [← hdc]
    exact Finset.sum_le_sum (fun u hu => hout u hu)
  obtain ⟨v0, hv0, hin⟩ := Finset.exists_le_of_sum_le hne hle
  have hcard :
      (insert v0 (S.filter (fun w => E v0 w) ∪ S.bipartiteBelow E v0)).card ≤ 2 * d + 1 := by
    have h1 := Finset.card_insert_le v0 (S.filter (fun w => E v0 w) ∪ S.bipartiteBelow E v0)
    have h2 := Finset.card_union_le (S.filter (fun w => E v0 w)) (S.bipartiteBelow E v0)
    have h3 := hout v0 hv0
    omega
  have hpos :
      0 < (S \ insert v0 (S.filter (fun w => E v0 w) ∪ S.bipartiteBelow E v0)).card := by
    have h1 :=
      Finset.le_card_sdiff (insert v0 (S.filter (fun w => E v0 w) ∪ S.bipartiteBelow E v0)) S
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at hw
  obtain ⟨hwS, hwn⟩ := hw
  refine ⟨v0, hv0, w, hwS, ?_, ?_, ?_⟩
  · intro h
    apply hwn
    rw [← h]
    exact Finset.mem_insert_self _ _
  · intro h
    exact hwn (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, h⟩)))
  · intro h
    exact hwn (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ ((Finset.mem_bipartiteBelow E).mpr ⟨hwS, h⟩)))

/-- In every matched pair at least one agent has a nonforward partner, so at least `n` agents
have a nonforward partner. -/
theorem nonforward_count {n : Nat} (M : Matching n) (T : Finset (Agent n))
    (hT : ∀ a, a ∈ T ↔ ¬ Forward a (M.partner a)) : n ≤ T.card := by
  have h1 : (Finset.univ \ T).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn M.partner ?_ ?_
    · intro a ha
      have ha2 : a ∉ T := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
      have hf : Forward a (M.partner a) := Classical.not_not.mp (fun hnf => ha2 ((hT a).mpr hnf))
      apply Finset.mem_coe.mpr
      apply (hT (M.partner a)).mpr
      rw [M.invol]
      exact forward_asymm a (M.partner a) hf
    · intro x _ y _ hxy
      have h2 := congrArg M.partner hxy
      rwa [M.invol, M.invol] at h2
  have h3 := Finset.le_card_sdiff T (Finset.univ : Finset (Agent n))
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- The candidate set: agents within the cap whose partner is not forward.  Together with
the rows above the cap they number at least `n`. -/
theorem exists_candidates {n : Nat} (M : Matching n) (K : Knowledge n) (h : Nat)
    (Heavy : Finset (Agent n)) (hLight : ∀ a, a ∉ Heavy → Light K h a) :
    ∃ S : Finset (Agent n), n ≤ S.card + Heavy.card ∧
      ∀ a ∈ S, Light K h a ∧ ¬ Forward a (M.partner a) := by
  classical
  refine ⟨(Finset.univ.filter (fun a => ¬ Forward a (M.partner a))) \ Heavy, ?_, ?_⟩
  · have hT := nonforward_count M (Finset.univ.filter (fun a => ¬ Forward a (M.partner a)))
      (fun a => ⟨fun ha => (Finset.mem_filter.mp ha).2,
        fun ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
    have h1 := Finset.le_card_sdiff Heavy
      (Finset.univ.filter (fun a => ¬ Forward a (M.partner a)))
    omega
  · intro a ha
    have ha2 := Finset.mem_sdiff.mp ha
    exact ⟨hLight a ha2.2, (Finset.mem_filter.mp ha2.1).2⟩

/-- Fewer than `n * n / 32` probes leave fewer than `n / 4` rows above a cap `h` with
`n < 8 * (h + 1)`, since each such row accounts for at least `h + 1` probes. -/
theorem heavy_count_bound (n h total heavy : Nat) (hh : n < 8 * (h + 1))
    (hheavy : heavy * (h + 1) ≤ total) (htotal : 32 * total < n * n) : 4 * heavy < n := by
  apply Classical.byContradiction
  intro hc
  have hc2 : n ≤ 4 * heavy := Nat.le_of_not_lt hc
  have h1 : n * n ≤ 4 * heavy * n := Nat.mul_le_mul_right n hc2
  have h2 : 4 * heavy * n ≤ 4 * heavy * (8 * (h + 1)) := Nat.mul_le_mul_left _ (Nat.le_of_lt hh)
  have h3 : 4 * heavy * (8 * (h + 1)) = 4 * 8 * (heavy * (h + 1)) :=
    Nat.mul_mul_mul_comm 4 heavy 8 (h + 1)
  omega

end RoomProbe

#print axioms RoomProbe.exists_free_pair
#print axioms RoomProbe.nonforward_count
#print axioms RoomProbe.exists_candidates
#print axioms RoomProbe.heavy_count_bound
