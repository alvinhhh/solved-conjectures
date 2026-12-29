import TightFrobenius
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial

/-! A constant covering equation persists when the shifts are multiplied
by any integer whose prime divisors exceed the number of shifts. -/

namespace TightCayley.Tiling

variable {I H : Type} [AddCommGroup H] [Fintype I]
    {a : I → H} {f : H → ℕ} {p r : ℕ}

theorem sum_bound (a : I → H) (small : ∀ x, f x ≤ 1) (x : H) :
    ∑ i, f (x + a i) ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _ : I, (1 : ℕ) := Finset.sum_le_sum (fun i _ => small _)
    _ = _ := by simp

theorem Covers.equal {b : I → H} {s : ℕ} (h : Covers a f r) (g : Covers b f s)
    (hi : 0 < Fintype.card I) : r = s := by
  apply Nat.eq_of_mul_eq_mul_left hi
  calc
    Fintype.card I * r = ∑ j, ∑ i, f (b j + a i) := by
      simp only [h _,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
    _ = ∑ i, ∑ j, f (a i + b j) := by
      rw [Finset.sum_comm]
      simp only [add_comm (b _) (a _)]
    _ = _ := by simp only [g _, Finset.sum_const, Finset.card_univ,Nat.nsmul_eq_mul]

theorem Covers.large_prime (h : Covers a f r) (hi : 0 < Fintype.card I)
    (small : ∀ x, f x ≤ 1) {q : ℕ} (hq : q.Prime) (ht : Fintype.card I < q) :
    Covers (fun i => q • a i) f r := by
  have h' : Covers (fun i => q • a i) f (Fintype.card I ^ (q-1) * r % q) := by
    intro x
    have le := sum_bound (fun i => q • a i) small x
    exact (Nat.mod_eq_of_lt (le.trans_lt ht)).symm.trans (h.dilate_mod hq x)
  rw [h.equal h' hi]
  exact h'

theorem Covers.large_factors (h : Covers a f r) (hi : 0 < Fintype.card I)
    (small : ∀ x, f x ≤ 1) (m : ℕ) (hm : 0 < m)
    (large : ∀ q : ℕ, q.Prime → q ∣ m → Fintype.card I < q) :
    Covers (fun i => m • a i) f r := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · simpa only [he,one_smul] using h
    obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨u,rfl⟩ := dvd
    have hu : 0 < u := Nat.pos_of_mul_pos_left hm
    have hlt : u < q*u := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hu
    have g := ih u hlt hu (fun t ht hd => large t ht (dvd_mul_of_dvd_right hd q))
    have b := g.large_prime hi small hq (large q hq (dvd_mul_right q u))
    simpa only [mul_smul] using b

theorem large_multiplier (hp : p.Prime) {t : ℕ} (ht : 0 < t) (lt : t < p) :
    ∃ m : ℕ, 0 < m ∧ m % p = t ∧ ∀ q : ℕ, q.Prime → q ∣ m → p < q := by
  have hc : p.Coprime (Nat.factorial (p-1)) :=
    hp.coprime_iff_not_dvd.mpr fun h => by have := hp.dvd_factorial.mp h; omega
  obtain ⟨m,hp',hf⟩ := Nat.chineseRemainder hc t 1
  have hm : m % p = t := Eq.trans hp' (Nat.mod_eq_of_lt lt)
  refine ⟨m,?_,hm,?_⟩
  · by_contra bad
    rw [Nat.eq_zero_of_not_pos bad,Nat.zero_mod] at hm
    omega
  intro q hq hd
  by_contra bad
  rcases (Nat.le_of_not_gt bad).lt_or_eq with l | e
  · have hdiv := Nat.dvd_factorial hq.pos (show q ≤ p-1 by omega)
    exact hq.not_dvd_one ((hf.dvd_iff hdiv).mp hd)
  · subst q
    have he := Nat.mod_eq_zero_of_dvd hd
    omega

end TightCayley.Tiling
