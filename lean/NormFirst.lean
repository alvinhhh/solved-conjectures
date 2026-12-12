import NormBasic

namespace InfinityGap
open Finset
variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {a c p q x : ℕ}

private theorem splitTail (w z : ι → ℕ) (i : ι) (k : ℕ) (hk : k ≤ z i) :
    ∃ y : ι → ℕ, mass w z = mass w y + w i * k := by
  classical
  let y := fun j => if j = i then z j - k else z j
  refine ⟨y, ?_⟩
  calc
    mass w z = ∑ j, (w j * y j + if j = i then w i * k else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [y, ← Nat.mul_add, Nat.sub_add_cancel hk]
      · simp [y, hj]
    _ = mass w y + w i * k := by simp [sum_add_distrib, mass]

private theorem reduceFirst (hc : 0 < c) (v : ι → ℕ) (hv : mass w v = a*c)
    (u : ℕ) (z : ι → ℕ) (hu : p < u) (hx : a*u + mass w z = x) :
    ∃ (r : ℕ) (y : ι → ℕ), p < r ∧ r ≤ p+c ∧ a*r + mass w y = x := by
  induction u using Nat.strong_induction_on generalizing z with
  | h u ih =>
    by_cases h : u ≤ p+c
    · exact ⟨u, z, hu, h, hx⟩
    refine ih (u-c) (by omega) (fun i => z i + v i) (by omega) ?_
    have hm : mass w (fun i => z i + v i) = mass w z + mass w v := by
      simp only [mass, Nat.mul_add, sum_add_distrib]
    rw [hm, hv, ← hx]
    calc
      _ = a * (u-c+c) + mass w z := by ring
      _ = _ := by rw [Nat.sub_add_cancel (show c ≤ u by omega)]

theorem first (ha : 0 < a) (hw : ∀ i, a < w i) (hc : 0 < c) (v : ι → ℕ)
    (hv : mass w v = a*c) (hp : a*a ≤ p) (hq : p < q) (h : HasLength a w x q) :
    ∃ (r : ℕ) (z : ι → ℕ), p < r ∧ r ≤ p+c ∧ a*r + mass w z = x := by
  obtain ⟨u, z, hx, _, _, hu | ⟨i, hi⟩⟩ := h
  · exact reduceFirst hc v hv u z (hu ▸ hq) hx
  have hd : a ≤ p / a := (Nat.le_div_iff_mul_le ha).2 hp
  have hm := Nat.mod_lt p ha
  have he := Nat.div_add_mod p a
  have hw' := Nat.mul_le_mul_right (p / a) (show a + 1 ≤ w i from hw i)
  rw [Nat.add_mul, Nat.one_mul] at hw'
  obtain ⟨y, hy⟩ := splitTail w z i (a * (p / a)) (by omega)
  refine reduceFirst hc v hv (u + w i * (p / a)) y (by omega) ?_
  rw [← hx, hy]
  ring

end InfinityGap
