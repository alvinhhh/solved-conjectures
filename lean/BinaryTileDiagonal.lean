import BinaryTileTriangle

/-! Rank-one binary forms with a common diagonal. -/

set_option autoImplicit false

namespace BinaryTile

variable {V : Type*} [Add V]

/-- An additive function choosing between two additive functions pointwise
agrees with one of them everywhere. -/
theorem additive_choice {a b c : V → Bit}
    (ha : ∀ x y, a (x + y) = a x + a y)
    (hb : ∀ x y, b (x + y) = b x + b y)
    (hc : ∀ x y, c (x + y) = c x + c y)
    (h : ∀ x, c x = a x ∨ c x = b x) : c = a ∨ c = b := by
  by_cases hall : ∀ x, c x = a x
  · exact Or.inl (funext hall)
  obtain ⟨x, hx⟩ := not_forall.mp hall
  have hxb := (h x).resolve_left hx
  right
  funext y
  rcases h y with hya | hyb
  · rcases h (x + y) with he | he
    · rw [hc, ha, hya] at he
      exact (hx (add_right_cancel he)).elim
    · rw [hc, hb, hxb] at he
      exact add_left_cancel he
  · exact hyb

/-- The nonempty common one-set of two forms determines at most two normals. -/
theorem normal_of_common_ones {a b c : V → Bit}
    (ha : ∀ x y, a (x + y) = a x + a y)
    (hb : ∀ x y, b (x + y) = b x + b y)
    (hc : ∀ x y, c (x + y) = c x + c y)
    {z : V} (az : a z = 1) (bz : b z = 1)
    (h : ∀ x, a x = 1 → b x = 1 → c x = 1) : c = a ∨ c = b := by
  apply additive_choice ha hb hc
  intro x
  rcases cases_bit (a x) with ax | ax <;> rcases cases_bit (b x) with bx | bx
  · have he := h (z + x) (by rw [ha, az, ax, add_zero]) (by rw [hb, bz, bx, add_zero])
    rw [hc, h z az bz] at he
    left
    rw [ax]
    exact add_left_cancel (he.trans (add_zero (1 : Bit)).symm)
  · rw [ax, bx]
    exact cases_bit (c x)
  · rw [ax, bx]
    exact (cases_bit (c x)).symm
  · exact Or.inl ((h x ax bx).trans ax.symm)

/-- A rank-one binary form is determined to be zero by its zero diagonal. -/
theorem rank_one_zero_of_diagonal {a b : V → Bit}
    (ha : ∀ x y, a (x + y) = a x + a y)
    (hb : ∀ x y, b (x + y) = b x + b y)
    (hd : ∀ x, a x * b x = 0) (x y : V) : a x * b y = 0 := by
  rcases cases_bit (a x) with ax | ax
  · rw [ax, zero_mul]
  rcases cases_bit (b y) with by' | by'
  · rw [by', mul_zero]
  have bx := hd x
  have ay := hd y
  rw [ax, one_mul] at bx
  rw [by', mul_one] at ay
  have he := hd (x + y)
  rw [ha, hb, ay, bx, add_zero, zero_add] at he
  exact he

/-- A zero normal or three distinct normals force all the forms to vanish. -/
theorem rank_one_zero_of_common_diagonal {ι : Type*} (n m : ι → V → Bit)
    (hn : ∀ i x y, n i (x + y) = n i x + n i y)
    (hm : ∀ i x y, m i (x + y) = m i x + m i y)
    (hd : ∀ i j x, n i x * m i x = n j x * m j x)
    (normals : (∃ i, n i = 0) ∨
      (∃ i j k, n i ≠ n j ∧ n i ≠ n k ∧ n j ≠ n k)) :
    ∀ i x y, n i x * m i y = 0 := by
  intro i
  refine rank_one_zero_of_diagonal (hn i) (hm i) ?_
  intro z
  rcases cases_bit (n i z * m i z) with hz | hz
  · exact hz
  exfalso
  have hone : ∀ j, n j z * m j z = 1 := fun j => (hd j i z).trans hz
  rcases normals with ⟨j, hj⟩ | ⟨r, s, t, hrs, hrt, hst⟩
  · have he := hone j
    rw [hj, Pi.zero_apply, zero_mul] at he
    exact zero_ne_one he
  · have nr : n r z = 1 := by
      rcases cases_bit (n r z) with h | h
      · have he := hone r
        rw [h, zero_mul] at he
        exact (zero_ne_one he).elim
      · exact h
    have mr := hone r
    rw [nr, one_mul] at mr
    have choices (j : ι) : n j = n r ∨ n j = m r := by
      apply normal_of_common_ones (hn r) (hm r) (hn j) nr mr
      intro x nx mx
      rcases cases_bit (n j x) with h | h
      · have he := hd j r x
        rw [h, zero_mul, nx, mx, one_mul] at he
        exact (zero_ne_one he).elim
      · exact h
    have hs := (choices s).resolve_left (Ne.symm hrs)
    have ht := (choices t).resolve_left (Ne.symm hrt)
    exact hst (hs.trans ht.symm)


end BinaryTile
