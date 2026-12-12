import RunBasic

/-! Spacing of primitive square roots at a common start. -/
namespace RunLength

variable {α : Type*} {w : ℕ → α} {i a b c : ℕ}

/-- The difference of two root lengths is a period of the shorter root. -/
private theorem difference_period {x : ℕ} (ha : Square w i a) (hb : Square w i b)
    (he : a + x = b) : ∀ t, t + x < a → w (i+t) = w (i+x+t) := by
  intro t ht
  calc
    w (i+t) = w (i+b+t) := hb.same t (by omega)
    _ = w (i+a+(x+t)) := by rw [show i+b+t = i+a+(x+t) by omega]
    _ = w (i+(x+t)) := (ha.same (x+t) (by omega)).symm
    _ = w (i+x+t) := by rw [Nat.add_assoc]

/-- To check a second period z it suffices to compare the first x offsets,
where x is an existing positive period. -/
private theorem extend_period {x z : ℕ} (hx : 0 < x)
    (per : ∀ t, t + x < a → w (i+t) = w (i+x+t))
    (base : ∀ t, t < x → t + z < a → w (i+t) = w (i+z+t)) :
    ∀ t, t + z < a → w (i+t) = w (i+z+t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases h : t < x
    · exact base t h ht
    calc
      w (i+t) = w (i+x+(t-x)) := by rw [show i+t = i+x+(t-x) by omega]
      _ = w (i+(t-x)) := (per (t-x) (by omega)).symm
      _ = w (i+z+(t-x)) := ih (t-x) (by omega) (by omega)
      _ = w (i+(z+(t-x))) := by rw [Nat.add_assoc]
      _ = w (i+x+(z+(t-x))) := per (z+(t-x)) (by omega)
      _ = w (i+z+t) := by rw [show i+x+(z+(t-x)) = i+z+t by omega]

theorem square_pair (ha : Square w i a) (hb : Square w i b) (hab : a < b) :
    5 ≤ b := by
  have htwo := ha.two
  have hgap : a + 1 ≠ b := by
    intro he
    have per := difference_period ha hb he
    have const : ∀ t < a, w (i+0) = w (i+t) := by
      intro t
      induction t with
      | zero => exact fun _ => rfl
      | succ t ih =>
        intro ht
        calc
          w (i+0) = w (i+t) := ih (by omega)
          _ = w (i+1+t) := per t ht
          _ = w (i+t.succ) := by rw [show i+1+t = i+t.succ by omega]
    apply ha.prim 1 (a-1) (by omega) (by omega) (by omega)
    · exact fun t ht => per t (by omega)
    · intro t ht
      have : t = 0 := by omega
      subst t
      simpa only [Nat.add_zero] using const (a-1) (by omega)
  have hdouble : a + a ≠ b := by
    intro he
    exact hb.prim a a (by omega) (by omega) he ha.same ha.same
  omega

theorem three_squares (ha : Square w i a) (hb : Square w i b) (hc : Square w i c)
    (hab : a < b) (hbc : b < c) : a + b ≤ c := by
  by_contra h
  let x := b-a
  let y := c-b
  let z := a-y
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have px := difference_period ha hb (show a + x = b by omega)
  have py := difference_period hb hc (show b + y = c by omega)
  apply ha.prim z y hz hy (by omega)
  · -- For t < x the letter at a+t is still in the longer root.
    have pz := extend_period (z := z) hx px (by
      intro t ht htz
      calc
        w (i+t) = w (i+a+t) := ha.same t (by omega)
        _ = w (i+y+(z+t)) := by rw [show i+a+t = i+y+(z+t) by omega]
        _ = w (i+(z+t)) := (py (z+t) (by omega)).symm
        _ = w (i+z+t) := by rw [Nat.add_assoc])
    exact fun t ht => pz t (by omega)
  · exact fun t ht => py t (by omega)

end RunLength
