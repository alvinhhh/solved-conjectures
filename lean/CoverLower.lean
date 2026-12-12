import CoverBasic

namespace CoverIndex
open Finset

/-- Translate all the chosen prime classes to zero. The missed points then land
among the coprime numbers in an interval of length `n`. -/
private lemma missed_le_totient {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) :
    #(range n \ hits n f) ≤ n.totient := by
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset (fun p => p - f p % p) id n.primeFactors
    (fun _ hp => (Nat.pos_of_mem_primeFactors hp).ne')
    (fun _ hp _ hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  rw [← Nat.filter_coprime_Ico_eq_totient n t]
  refine card_le_card_of_injOn (fun x => t + x) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro x hx
  obtain ⟨hxn, hmiss⟩ := mem_sdiff.mp hx
  have hxlt := mem_range.mp hxn
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hxlt _⟩,
    Nat.coprime_of_dvd ?_⟩
  intro p hp hpn hpx
  have ht0 : t + f p ≡ 0 [MOD p] := by
    have htp : t ≡ p - f p % p [MOD p] := ht p (hp.mem_primeFactors hpn hn.ne')
    refine (htp.add (Nat.mod_modEq (f p) p).symm).trans ?_
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
  have hxp : x ≡ f p [MOD p] :=
    Nat.ModEq.add_left_cancel' t ((Nat.modEq_zero_iff_dvd.mpr hpx).trans ht0.symm)
  exact hmiss (mem_biUnion.mpr ⟨p, mem_mods.mpr ⟨hp.ne_one, hpn, hn.ne'⟩,
    mem_cell.mpr ⟨hxlt, hxp⟩⟩)

private lemma totient_mul_le (d k : ℕ) : (d * k).totient ≤ d * k.totient := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left p ih)
    by_cases h : p ∣ a * k
    · exact (Nat.totient_mul_of_prime_of_dvd hp h).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- Sum the bounds `φ(n) / d ≤ φ(n / d)` over the divisors of `n`. -/
private lemma mass_totient_le {n : ℕ} (hn : 0 < n) :
    (1 + mass n) * n.totient ≤ (n : ℚ) := by
  have hmass : 1 + mass n = ∑ d ∈ n.divisors, (1 : ℚ) / d := by
    rw [← add_sum_erase _ _ (Nat.one_mem_divisors.mpr hn.ne')]
    simp only [mass, mods, Nat.cast_one, div_one]
  rw [hmass, sum_mul]
  calc
    _ ≤ ∑ d ∈ n.divisors, ((n / d).totient : ℚ) := by
      refine sum_le_sum fun d hd => ?_
      have hdpos : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have h := totient_mul_le d (n / d)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at h
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdpos, mul_comm]
      exact_mod_cast h
    _ = (n : ℚ) := by
      rw [← Nat.cast_sum, Nat.sum_div_divisors n Nat.totient, Nat.sum_totient]

theorem lower {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) :
    (n : ℚ) * mass n / (1 + mass n) ≤ (#(hits n f) : ℚ) := by
  have h : n ≤ #(hits n f) + n.totient := by
    have hmiss := missed_le_totient hn f
    have hsub : hits n f ⊆ range n := points_subset n (mods n) f
    rw [card_sdiff_of_subset hsub, card_range] at hmiss
    omega
  have hq : (n : ℚ) ≤ (#(hits n f) : ℚ) + n.totient := by exact_mod_cast h
  have hpos : 0 < 1 + mass n := add_pos_of_pos_of_nonneg one_pos (mass_nonneg n)
  rw [div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hq hpos.le, mass_totient_le hn]

end CoverIndex
