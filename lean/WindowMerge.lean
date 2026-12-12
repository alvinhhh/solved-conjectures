import WindowOrders
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Prod.Lex.Basic

/-!
Glue two interval rankings along their common positions. Each new position
is placed after the last common predecessor in the left order. Its rank
in the right interval breaks ties without disturbing either ranking.
-/

namespace PackingCutoff
open Finset

variable {l m n : ℕ}

/-- The right interval begins at offset d in the left interval.
The shared positions have the same relative order. -/
def Compatible (left : Perm l) (d : ℕ) (right : Perm m) : Prop :=
  ∀ x < l-d, ∀ y < l-d,
    rank left (d+x) < rank left (d+y) ↔ rank right x < rank right y

private def anchor (left : Perm l) (d : ℕ) (right : Perm m) (x : ℕ) : ℕ :=
  ((range (l-d)).filter fun j => rank right j ≤ rank right x).sup
    (fun j => rank left (d+j))

private theorem anchor_mono (left : Perm l) (d : ℕ) (right : Perm m) {x y : ℕ}
    (h : rank right x ≤ rank right y) :
    anchor left d right x ≤ anchor left d right y := by
  apply Finset.sup_mono
  intro i hi
  obtain ⟨hi, hix⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, hix.trans h⟩

private theorem anchor_shared {left : Perm l} {d : ℕ} {right : Perm m}
    (hc : Compatible left d right) {x : ℕ} (hx : x < l-d) :
    anchor left d right x = rank left (d+x) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨hj, hle⟩ := mem_filter.mp hj
    exact le_of_not_gt fun hgt =>
      (not_lt.mpr hle) ((hc x hx j (mem_range.mp hj)).mp hgt)
  · exact Finset.le_sup (f := fun j => rank left (d+j))
      (mem_filter.mpr ⟨mem_range.mpr hx, le_rfl⟩)

private def joinedKey (left : Perm l) (d : ℕ) (right : Perm m) (x : ℕ) : ℕ ×ₗ ℕ :=
  if x < d then toLex (rank left x, 0)
  else toLex (anchor left d right (x-d), rank right (x-d))

private theorem joined_right (left : Perm l) (d : ℕ) (right : Perm m) (x : ℕ) :
    joinedKey left d right (d+x) = toLex (anchor left d right x, rank right x) := by
  rw [joinedKey, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem joined_left {left : Perm l} {d : ℕ} {right : Perm m}
    (hc : Compatible left d right) {x : ℕ} (hx : x < l) :
    joinedKey left d right x = toLex (rank left x, if x < d then 0 else rank right (x-d)) := by
  by_cases h : x < d
  · rw [joinedKey, ite_eq_left h, ite_eq_left h]
  · rw [joinedKey, ite_eq_right h, ite_eq_right h,
      anchor_shared hc (by omega : x-d < l-d), Nat.add_sub_of_le (by omega : d ≤ x)]

private theorem joined_injective (left : Perm l) (d : ℕ) (right : Perm m)
    (hd : d ≤ l) (hn : n = d+m) :
    ∀ x < n, ∀ y < n, joinedKey left d right x = joinedKey left d right y → x = y := by
  intro x hx y hy he
  unfold joinedKey at he
  by_cases h : x < d
  · rw [ite_eq_left h] at he
    by_cases h' : y < d
    · rw [ite_eq_left h'] at he
      exact rank_inj left (h.trans_le hd) (h'.trans_le hd)
        (congrArg Prod.fst (toLex.injective he))
    · rw [ite_eq_right h'] at he
      have hz : 0 = rank right (y-d) := congrArg Prod.snd (toLex.injective he)
      exact ((rank_pos right (by omega : y-d < m)).ne hz).elim
  · rw [ite_eq_right h] at he
    by_cases h' : y < d
    · rw [ite_eq_left h'] at he
      have hz : rank right (x-d) = 0 := congrArg Prod.snd (toLex.injective he)
      exact ((rank_pos right (by omega : x-d < m)).ne' hz).elim
    · rw [ite_eq_right h'] at he
      have he' : rank right (x-d) = rank right (y-d) := congrArg Prod.snd (toLex.injective he)
      have := rank_inj right (by omega : x-d < m) (by omega : y-d < m) he'
      omega

/-- Two compatible permutations extend to an order of their union. The
ambient length equality allows callers to use their own indexing formulas. -/
theorem merge_orders (left : Perm l) (d : ℕ) (right : Perm m)
    (hd : d ≤ l) (hl : l ≤ n) (hn : n = d+m) (hc : Compatible left d right) :
    ∃ p : Perm n, Agrees p 0 left ∧ Agrees p d right := by
  obtain ⟨p, hp⟩ := standardize n (joinedKey left d right)
    (joined_injective left d right hd hn)
  refine ⟨p, ?_, ?_⟩
  · intro x hx y hy
    rw [zero_add, zero_add, hp x (hx.trans_le hl) y (hy.trans_le hl),
      joined_left hc hx, joined_left hc hy, Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (hlt | ⟨heq, hlt⟩)
      · exact hlt
      · have hxy := rank_inj left hx hy heq
        subst y
        exact (lt_irrefl _ hlt).elim
    · intro hlt
      exact Or.inl hlt
  · intro x hx y hy
    rw [hp (d+x) (by omega) (d+y) (by omega), joined_right, joined_right,
      Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (hlt | ⟨_, hlt⟩)
      · exact lt_of_not_ge fun hge => (not_lt.mpr (anchor_mono left d right hge)) hlt
      · exact hlt
    · intro hlt
      rcases (anchor_mono left d right hlt.le).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hlt⟩

/-- The standardized restrictions realize precisely the compatible pairs. -/
theorem merge_iff (left : Perm l) (d : ℕ) (right : Perm m)
    (hd : d ≤ l) (hl : l ≤ n) (hn : n = d+m) :
    (∃ p : Perm n, restrict p 0 l (by omega) = left ∧
      restrict p d m (by omega) = right) ↔ Compatible left d right := by
  simp only [restrict_eq_iff]
  constructor
  · rintro ⟨p, hL, hR⟩ x hx y hy
    have h := hL (d+x) (by omega) (d+y) (by omega)
    rw [zero_add, zero_add] at h
    exact h.symm.trans (hR x (by omega) y (by omega))
  · exact merge_orders left d right hd hl hn

end PackingCutoff

#print axioms PackingCutoff.merge_orders
#print axioms PackingCutoff.merge_iff
