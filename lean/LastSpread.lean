import LastBasic

namespace LastGap

private theorem shift_bit {W d z x : Nat} (hx : x < W) :
    ((z <<< d) &&& mask W).testBit x = true ↔
      ∃ y : Nat, z.testBit y = true ∧ d + y = x := by
  have hm : (mask W).testBit x = true := by simp [mask, Nat.shiftLeft_eq, hx]
  simp only [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨hd, hz⟩
    exact ⟨x - d, hz, by omega⟩
  · rintro ⟨y, hz, rfl⟩
    exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hz⟩

private theorem spread_bit {W a i z x : Nat} (hx : x < W) :
    (spread W a i z).testBit x = true ↔
      ∃ y t : Nat, t < 2^i ∧ z.testBit y = true ∧ a * t + y = x := by
  induction i generalizing x with
  | zero =>
    rw [spread, Nat.pow_zero]
    constructor
    · intro hz
      exact ⟨x, 0, by decide, hz, by simp⟩
    · rintro ⟨y, t, ht, hz, he⟩
      have : t = 0 := by omega
      simp [this] at he
      exact he ▸ hz
  | succ i ih =>
    have hs : 1 <<< i = 2^i := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    simp only [spread, hs, Nat.testBit_or, Bool.or_eq_true, shift_bit hx, Nat.pow_succ]
    constructor
    · rintro (hb | ⟨u, hu, he⟩)
      · obtain ⟨y, t, ht, hz, he⟩ := (ih hx).mp hb
        exact ⟨y, t, by omega, hz, he⟩
      · obtain ⟨y, t, ht, hz, hy⟩ := (ih (show u < W by omega)).mp hu
        exact ⟨y, 2^i + t, by omega, hz, by rw [Nat.mul_add]; omega⟩
    · rintro ⟨y, t, ht, hz, he⟩
      by_cases hl : t < 2^i
      · exact Or.inl ((ih hx).mpr ⟨y, t, hl, hz, he⟩)
      · have hsum : a * 2^i + (a * (t - 2^i) + y) = x := by
          rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
          exact he
        have hu : a * (t - 2^i) + y < W := by omega
        exact Or.inr ⟨_, (ih hu).mpr ⟨y, t - 2^i, by omega, hz, rfl⟩, hsum⟩

theorem takePos_bit {W s a z x : Nat} (hx : x < W) (hfit : W ≤ a * 2^s) :
    (takePos W s a z).testBit x = true ↔
      ∃ y t : Nat, z.testBit y = true ∧ a * (t+1) + y = x := by
  rw [takePos, spread_bit hx]
  constructor
  · rintro ⟨u, t, _, hu, he⟩
    obtain ⟨y, hy, ha⟩ := (shift_bit (show u < W by omega)).mp hu
    exact ⟨y, t, hy, by rw [Nat.mul_succ]; omega⟩
  · rintro ⟨y, t, hy, he⟩
    rw [Nat.mul_succ] at he
    have ht : t < 2^s := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left a h
      omega
    have hu : a + y < W := by omega
    exact ⟨a + y, t, ht, (shift_bit hu).mpr ⟨y, hy, rfl⟩, by omega⟩

theorem takePos_zero (W s a : Nat) : takePos W s a 0 = 0 := by
  have h : spread W a s 0 = 0 := by
    induction s with
    | zero => rfl
    | succ s ih => simp [spread, ih]
  simpa [takePos] using h

end LastGap
