import SchreierInverse

/-! Turning the formulas into fixed integer coefficients with a common shift bound. -/
namespace SchreierCount
open Finset

/-- One vector of integral coefficients works at every positive index. -/
def Combination (d : ℕ) (f g : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℤ, ∀ n : ℕ, 0 < n →
    g n = ∑ j ∈ range (d+1), c j * f (n+j)

variable {d p q a b : ℕ} {f g h : ℕ → ℤ}

private lemma replace_values (hc : Combination d f g)
    (he : ∀ n : ℕ, 0 < n → g n = h n) : Combination d f h := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, fun n hn => (he n hn).symm.trans (hc n hn)⟩

private lemma shift_coeffs (ha : a ≤ d) :
    Combination d f (fun n => f (n+a)) := by
  refine ⟨fun j => if j = a then 1 else 0, fun n _ => ?_⟩
  rw [sum_eq_single_of_mem a (mem_range.mpr (by omega : a < d+1))]
  · simp
  · intro j _ hj; simp [hj]

private lemma minus_coeffs (hg : Combination d f g) (hh : Combination d f h) :
    Combination d f (fun n => g n - h n) := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨v, hv⟩ := hh
  exact ⟨fun j => c j - v j, fun n hn => by
    simp only [sub_mul, sum_sub_distrib, hc n hn, hv n hn]⟩

private lemma plus_coeffs (hg : Combination d f g) (hh : Combination d f h) :
    Combination d f (fun n => g n + h n) := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨v, hv⟩ := hh
  exact ⟨fun j => c j + v j, fun n hn => by
    simp only [add_mul, sum_add_distrib, hc n hn, hv n hn]⟩

private lemma sum_coeffs (k : ℕ) (u : ℕ → ℕ → ℤ)
    (hu : ∀ j < k, Combination d f (u j)) :
    Combination d f (fun n => ∑ j ∈ range k, u j n) := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ _ => by simp⟩
  | succ k ih =>
    have hr := plus_coeffs (ih fun j hj => hu j (by omega)) (hu k (by omega))
    exact replace_values hr fun n _ => (sum_range_succ (fun j => u j n) k).symm

theorem difference_coeffs (hab : a + b ≤ d) :
    Combination d f (fun n => diff b f (n+a)) := by
  induction b generalizing a with
  | zero => exact shift_coeffs (by omega)
  | succ b ih =>
    have h₁ := ih (a := a+1) (by omega)
    have h₂ := ih (a := a) (by omega)
    apply replace_values (minus_coeffs h₁ h₂)
    intro n _
    rw [diff, Nat.add_assoc]

theorem forward_coeffs (hp : 0 < p) (hq : 0 < q) (hb : b ≤ q)
    (he : p*b = q*a + 1) :
    Combination (p+q-1) (ordinary p q) (maximal p q) := by
  have ha : a < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    have ht := Nat.mul_le_mul_left p hb
    rw [Nat.mul_comm p q] at ht
    omega
  have hs : Combination (p+q-1) (ordinary p q) (ordinary p q) :=
    shift_coeffs (a := 0) (Nat.zero_le _)
  have hd := difference_coeffs (f := ordinary p q) (by omega : a+b ≤ p+q-1)
  exact replace_values (minus_coeffs hs hd) fun _ hn => (one_step hp hq hn he).symm

theorem reverse_coeffs (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    Combination (p+q-1) (maximal p q) (ordinary p q) := by
  let f := maximal p q
  have hid : Combination (p+q-1) f f := shift_coeffs (a := 0) (Nat.zero_le _)
  have hq' := difference_coeffs (f := f) (by omega : p+(q-1) ≤ p+q-1)
  have hs : Combination (p+q-1) f
      (fun n => ∑ j ∈ range (q-1), diff j f (n+1+p*(j+1)/q)) := by
    apply sum_coeffs (q-1) (fun j n => diff j f (n+1+p*(j+1)/q))
    intro j hj
    have ht : p*(j+1)/q < p := by
      rw [Nat.div_lt_iff_lt_mul hq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp
    have hv := difference_coeffs (f := f) (by omega : 1+p*(j+1)/q+j ≤ p+q-1)
    apply replace_values hv
    intro n _
    rw [Nat.add_assoc]
  exact replace_values (plus_coeffs (plus_coeffs hid hq') hs)
    fun n hn => (inverse hp hq hc hn).symm

end SchreierCount
