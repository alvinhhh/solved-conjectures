import ThetaIntervals

/-! Periods forced by two fixed tails. -/
namespace ThetaWords

variable {α : Type*} {τ : α → α} {w : ℕ → α} {l r i p g n a b c : ℕ}

/-- A run may be followed through any number of shifts. -/
theorem run_shift (hp : Run w l r p) (x k : ℕ) (hx : l ≤ x) (hk : x + k * p < r) :
    w x = w (x + k * p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : x + (k + 1) * p = x + k * p + p := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [he] at hk ⊢
    exact (ih (by omega)).trans (hp _ (by omega) hk)

/-- In a run starting at zero, a letter depends only on its residue. -/
theorem run_mod (hp : Run w 0 r p) (x : ℕ) (hx : x < r) : w x = w (x % p) := by
  have he : x % p + x / p * p = x := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div x p
  have h := run_shift hp (x % p) (x / p) (Nat.zero_le _) (by rw [he]; exact hx)
  rw [he] at h
  exact h.symm

/-- Two fixed tails give a period of the longer one. -/
theorem tail_period (ht : Function.Involutive τ) (ha : Rep τ w n a) (hb : Rep τ w n b)
    (hab : a < b) : Run w (2 * a) n (2 * (b - a)) := by
  intro x hx hr
  have h1 := ha.tail x hx (by omega)
  have h2 := hb.tail (x + 2 * (b - a)) (by omega) hr
  have he : n - 1 - (x + 2 * (b - a)) + 2 * b = n - 1 - x + 2 * a := by omega
  rw [he] at h2
  have h3 := congrArg τ (h1.trans h2.symm)
  exact ht.injective h3

/-- A fixed tail starting at a multiple of a period makes the whole word fixed. -/
theorem fixed_of_period (hm : Mirror τ w i n) (hi : i ≤ n) (hp : Run w 0 n p)
    (hpi : p ∣ i) (hlen : i + p ≤ n) (hpos : 0 < p) : Mirror τ w 0 n := by
  intro x _ hx
  have hlt : x % p < p := Nat.mod_lt x hpos
  have hle : x % p ≤ x := Nat.mod_le x p
  obtain ⟨m, rfl⟩ := hpi
  have h1 : w x = w (p * m + x % p) := by
    rw [run_mod hp x hx, run_mod hp (p * m + x % p) (by omega),
      Nat.mul_add_mod, Nat.mod_mod]
  have h2 := hm (p * m + x % p) (by omega) (by omega)
  have he : n - 1 - (p * m + x % p) + p * m = n - 1 - x % p := by omega
  have hd : n - 1 - x + x / p * p = n - 1 - x % p := by
    have hq := Nat.mod_add_div x p
    rw [Nat.mul_comm p] at hq
    omega
  have h3 := run_shift hp (n - 1 - x) (x / p) (Nat.zero_le _) (by omega)
  rw [hd] at h3
  rw [he] at h2
  rw [Nat.add_zero, h1, h2, h3]

/-- Two repetitions cannot share a smaller period dividing both lengths. -/
theorem common_forbidden (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (hb : Rep τ w n b) (hc : Rep τ w n c) (hbc : b < c)
    (hpos : 0 < g) (hgb : g ∣ b) (hgc : g ∣ c)
    (hp : Run w 0 (2 * c) g) : False := by
  have hn := hc.size
  have hs := tail_period ht hb hc hbc
  have hgd : g ∣ c - b := Nat.dvd_sub hgc hgb
  have hle : g ≤ c - b := Nat.le_of_dvd (by omega) hgd
  have hg2 : g ∣ 2 * (c - b) := Dvd.dvd.mul_left hgd 2
  have key : ∀ x : ℕ, x < n → w x = w (x % g) := by
    intro x hx
    by_cases h : x < 2 * c
    · exact run_mod hp x h
    · have hlt := Nat.mod_lt (x - 2 * b) (show 0 < 2 * (c - b) by omega)
      have hq := Nat.mod_add_div (x - 2 * b) (2 * (c - b))
      rw [Nat.mul_comm (2 * (c - b)) (_ / _)] at hq
      have he : 2 * b + (x - 2 * b) % (2 * (c - b)) +
          (x - 2 * b) / (2 * (c - b)) * (2 * (c - b)) = x := by omega
      have h1 := run_shift hs (2 * b + (x - 2 * b) % (2 * (c - b)))
        ((x - 2 * b) / (2 * (c - b))) (by omega) (by omega)
      rw [he] at h1
      have h2 := run_mod hp (2 * b + (x - 2 * b) % (2 * (c - b))) (by omega)
      have h3 : (2 * b + (x - 2 * b) % (2 * (c - b))) % g = x % g := by
        obtain ⟨t, ht'⟩ := Dvd.dvd.mul_left hg2 ((x - 2 * b) / (2 * (c - b)))
        rw [ht'] at he
        rw [← Nat.add_mul_mod_self_left _ g t, he]
      rw [← h1, h2, h3]
  have hr : Run w 0 n g := by
    intro x _ hx
    rw [key x (by omega), key (x + g) hx, Nat.add_mod_right]
  exact hw (fixed_of_period hb.tail hb.size hr (Dvd.dvd.mul_left hgb 2) (by omega) hpos)

end ThetaWords

#print axioms ThetaWords.run_shift
#print axioms ThetaWords.run_mod
#print axioms ThetaWords.tail_period
#print axioms ThetaWords.fixed_of_period
#print axioms ThetaWords.common_forbidden
