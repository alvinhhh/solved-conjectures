import ShareModel

/-! Every allocation that respects the intersections of two of the intended
partitions leaves some person with value at most 30. Goods in a common
intersection are merged into one cell; a pruned search over the owners of the
cells shows that the demands 31, 31, 31 cannot all be met. -/
namespace PairShares

/-- A merged cell: a representative good and its value to each person. -/
private structure Cell where
  item : Item
  at0 : ℕ
  at1 : ℕ
  at2 : ℕ

private def paid (x : Partition) (f : Cell → ℕ) (i : Person) : List Cell → ℕ
  | [] => 0
  | w :: ws => f w * inBundle (x w.item) i + paid x f i ws

private def total (f : Cell → ℕ) : List Cell → ℕ
  | [] => 0
  | w :: ws => f w + total f ws

private def top (w : Cell) : ℕ := max w.at0 (max w.at1 w.at2)

/-- A certificate that the residual demands a, b, c cannot all be met. -/
private def blocked : List Cell → ℕ → ℕ → ℕ → Bool
  | [], a, b, c => decide (0 < a + b + c)
  | w :: ws, a, b, c =>
    decide (total top (w :: ws) < a + b + c) ||
    decide (total Cell.at0 (w :: ws) < a) ||
    decide (total Cell.at1 (w :: ws) < b) ||
    decide (total Cell.at2 (w :: ws) < c) ||
    (blocked ws (a - w.at0) b c && blocked ws a (b - w.at1) c &&
      blocked ws a b (c - w.at2))

private theorem paid_le (x : Partition) (f : Cell → ℕ) (i : Person) (ws : List Cell) :
    paid x f i ws ≤ total f ws := by
  induction ws with
  | nil => exact le_refl 0
  | cons w ws ih =>
    simp only [paid, total, inBundle]
    split <;> omega

private theorem paid_top (x : Partition) (ws : List Cell) :
    paid x Cell.at0 0 ws + paid x Cell.at1 1 ws + paid x Cell.at2 2 ws ≤ total top ws := by
  induction ws with
  | nil => exact le_refl 0
  | cons w ws ih =>
    rcases three_cases (x w.item) with h | h | h <;>
      simp [paid, total, top, inBundle, h] <;> omega

private theorem blocked_sound (x : Partition) (ws : List Cell) :
    ∀ a b c, blocked ws a b c = true →
      ¬ (a ≤ paid x Cell.at0 0 ws ∧ b ≤ paid x Cell.at1 1 ws ∧ c ≤ paid x Cell.at2 2 ws) := by
  induction ws with
  | nil =>
    intro a b c h
    simp only [blocked, decide_eq_true_eq] at h
    simp only [paid]
    omega
  | cons w ws ih =>
    intro a b c h
    have t := paid_top x (w :: ws)
    have t0 := paid_le x Cell.at0 0 (w :: ws)
    have t1 := paid_le x Cell.at1 1 (w :: ws)
    have t2 := paid_le x Cell.at2 2 (w :: ws)
    simp only [blocked, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | h) | h) | ⟨⟨h0, h1⟩, h2⟩
    · omega
    · omega
    · omega
    · omega
    · have k0 := ih _ _ _ h0
      have k1 := ih _ _ _ h1
      have k2 := ih _ _ _ h2
      clear t t0 t1 t2
      rcases three_cases (x w.item) with e | e | e <;>
        simp [paid, inBundle, e] <;> omega

private theorem finish (x : Partition) (ws : List Cell) (h : blocked ws 31 31 31 = true)
    (h0 : value (base 0) x 0 = paid x Cell.at0 0 ws)
    (h1 : value (base 1) x 1 = paid x Cell.at1 1 ws)
    (h2 : value (base 2) x 2 = paid x Cell.at2 2 ws) :
    ∃ i, value (base i) x i ≤ 30 := by
  have k := blocked_sound x ws 31 31 31 h
  rw [← h0, ← h1, ← h2] at k
  by_cases a : value (base 0) x 0 ≤ 30
  · exact ⟨0, a⟩
  by_cases b : value (base 1) x 1 ≤ 30
  · exact ⟨1, b⟩
  exact ⟨2, by omega⟩

private theorem row0 (x : Partition) : value (base 0) x 0 =
    0 * inBundle (x 0) 0 + 20 * inBundle (x 1) 0 + 11 * inBundle (x 2) 0 + 18 * inBundle (x 3) 0 +
      1 * inBundle (x 4) 0 + 9 * inBundle (x 5) 0 + 3 * inBundle (x 6) 0 + 9 * inBundle (x 7) 0 +
      5 * inBundle (x 8) 0 + 1 * inBundle (x 9) 0 + 15 * inBundle (x 10) 0 + 1 * inBundle (x 11) 0 := by
  rw [value, sum_items]
  rfl

private theorem row1 (x : Partition) : value (base 1) x 1 =
    1 * inBundle (x 0) 1 + 21 * inBundle (x 1) 1 + 11 * inBundle (x 2) 1 + 18 * inBundle (x 3) 1 +
      1 * inBundle (x 4) 1 + 8 * inBundle (x 5) 1 + 3 * inBundle (x 6) 1 + 8 * inBundle (x 7) 1 +
      4 * inBundle (x 8) 1 + 1 * inBundle (x 9) 1 + 17 * inBundle (x 10) 1 + 0 * inBundle (x 11) 1 := by
  rw [value, sum_items]
  rfl

private theorem row2 (x : Partition) : value (base 2) x 2 =
    1 * inBundle (x 0) 2 + 21 * inBundle (x 1) 2 + 11 * inBundle (x 2) 2 + 18 * inBundle (x 3) 2 +
      1 * inBundle (x 4) 2 + 8 * inBundle (x 5) 2 + 3 * inBundle (x 6) 2 + 8 * inBundle (x 7) 2 +
      6 * inBundle (x 8) 2 + 0 * inBundle (x 9) 2 + 15 * inBundle (x 10) 2 + 1 * inBundle (x 11) 2 := by
  rw [value, sum_items]
  rfl

private def cells01 : List Cell :=
  [⟨0, 20, 22, 22⟩, ⟨3, 19, 19, 19⟩, ⟨10, 16, 17, 16⟩, ⟨7, 14, 12, 14⟩, ⟨2, 11, 11, 11⟩, ⟨5, 9, 8, 8⟩, ⟨6, 3, 3, 3⟩, ⟨9, 1, 1, 0⟩]

private theorem loss01 (x : Partition) (h : Whole (intended 0) (intended 1) x) :
    ∃ i, value (base i) x i ≤ 30 := by
  have e1 : x 1 = x 0 := h 1 0 rfl rfl
  have e4 : x 4 = x 3 := h 4 3 rfl rfl
  have e11 : x 11 = x 10 := h 11 10 rfl rfl
  have e8 : x 8 = x 7 := h 8 7 rfl rfl
  refine finish x cells01 (by decide +kernel) ?_ ?_ ?_
  · rw [row0, e1, e4, e11, e8]
    simp only [cells01, paid]
    ring
  · rw [row1, e1, e4, e11, e8]
    simp only [cells01, paid]
    ring
  · rw [row2, e1, e4, e11, e8]
    simp only [cells01, paid]
    ring

private def cells02 : List Cell :=
  [⟨7, 24, 25, 23⟩, ⟨1, 20, 21, 21⟩, ⟨3, 18, 18, 18⟩, ⟨0, 11, 12, 12⟩, ⟨5, 9, 8, 8⟩, ⟨8, 6, 5, 6⟩, ⟨4, 4, 4, 4⟩, ⟨11, 1, 0, 1⟩]

private theorem loss02 (x : Partition) (h : Whole (intended 0) (intended 2) x) :
    ∃ i, value (base i) x i ≤ 30 := by
  have e10 : x 10 = x 7 := h 10 7 rfl rfl
  have e2 : x 2 = x 0 := h 2 0 rfl rfl
  have e9 : x 9 = x 8 := h 9 8 rfl rfl
  have e6 : x 6 = x 4 := h 6 4 rfl rfl
  refine finish x cells02 (by decide +kernel) ?_ ?_ ?_
  · rw [row0, e10, e2, e9, e6]
    simp only [cells02, paid]
    ring
  · rw [row1, e10, e2, e9, e6]
    simp only [cells02, paid]
    ring
  · rw [row2, e10, e2, e9, e6]
    simp only [cells02, paid]
    ring

private def cells12 : List Cell :=
  [⟨1, 21, 22, 21⟩, ⟨3, 18, 18, 18⟩, ⟨10, 15, 17, 15⟩, ⟨2, 12, 11, 12⟩, ⟨5, 9, 8, 8⟩, ⟨7, 9, 8, 8⟩, ⟨4, 6, 5, 7⟩, ⟨6, 3, 3, 3⟩, ⟨0, 0, 1, 1⟩]

private theorem loss12 (x : Partition) (h : Whole (intended 1) (intended 2) x) :
    ∃ i, value (base i) x i ≤ 30 := by
  have e9 : x 9 = x 1 := h 9 1 rfl rfl
  have e11 : x 11 = x 2 := h 11 2 rfl rfl
  have e8 : x 8 = x 4 := h 8 4 rfl rfl
  refine finish x cells12 (by decide +kernel) ?_ ?_ ?_
  · rw [row0, e9, e11, e8]
    simp only [cells12, paid]
    ring
  · rw [row1, e9, e11, e8]
    simp only [cells12, paid]
    ring
  · rw [row2, e9, e11, e8]
    simp only [cells12, paid]
    ring

private theorem Whole.swap {p q x : Partition} (h : Whole p q x) : Whole q p x :=
  fun g k a b => h g k b a

theorem base_loss (x : Partition) (hp : Preserves intended x) :
    ∃ i, value (base i) x i ≤ 30 := by
  obtain ⟨i, j, n, h⟩ := hp
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl
  · exact absurd rfl n
  · exact loss01 x h
  · exact loss02 x h
  · exact loss01 x h.swap
  · exact absurd rfl n
  · exact loss12 x h
  · exact loss02 x h.swap
  · exact loss12 x h.swap
  · exact absurd rfl n

end PairShares

#print axioms PairShares.base_loss
