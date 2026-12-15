import SingletonBlock
import SingletonInverse
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

theorem weaken {n : ℕ} {r t : ℝ} (h : Witness n r) (ht : t ≤ r) : Witness n t := by
  obtain ⟨ι, inst, dec, hc, f, a, b, hab, hp, he, hr, ha, hb⟩ := h
  exact ⟨ι, inst, dec, hc, f, a, b, hab, hp, he, hr, ha, ht.trans hb⟩

theorem block_lower {s k n : ℕ} (hk : 2^s = k+3) (hn : 2*(k+3) ≤ n) :
    Witness n ((((k : ℝ)+3)/4)^k) :=
  to_witness (pad (block s k hk) hn)

theorem all_sizes (n : ℕ) (hn : 16 ≤ n) :
    Witness n (((n : ℝ)/16)^(n/4-3)) := by
  let s := Nat.log 2 (n/2)
  have hl : 2^s ≤ n/2 := Nat.pow_log_le_self 2 (by omega)
  have hu : n/2 < 2^s * 2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (n/2)
  let k := 2^s - 3
  have hk : 2^s = k + 3 := by unfold k; omega
  apply weaken (block_lower hk (n := n) (by omega))
  have ha : (1 : ℝ) ≤ (n : ℝ)/16 := by
    have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h]
  have hb : (n : ℝ) ≤ 4*((k : ℝ)+3) := by
    exact_mod_cast (show n ≤ 4*(k+3) by omega)
  exact (pow_le_pow_right₀ ha (show n/4-3 ≤ k by omega)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith only [hb]) _)

theorem beats_base {b : ℝ} {n : ℕ} (hb : 1 ≤ b) (hn : 32 ≤ n) (h : 16*b^8 ≤ n) :
    Witness n (b^n) := by
  apply weaken (all_sizes n (by omega))
  calc
    _ ≤ b^(8*(n/4-3)) := pow_le_pow_right₀ hb (by omega)
    _ = (b^8)^(n/4-3) := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [h]) _

/-- For every positive exponential base, higher ratios occur at every sufficiently
large size, even if one requires the rank to span an extreme ray. -/
theorem superexponential {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = n ∧
      ∃ (f : Finset ι → ℝ) (a c : ι), a ≠ c ∧ Poly f ∧ Extreme f ∧ Reduced f a ∧
        f {a} = 1 ∧ b^n < f {c} / f {a} := by
  obtain ⟨m, hm⟩ := exists_nat_gt (16*(b+1)^8)
  refine ⟨m+32, fun n hn => ?_⟩
  have hl : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  obtain ⟨ι, inst, dec, hc, f, a, c, hac, hp, he, hr, ha, hf⟩ :=
    beats_base (b := b+1) (n := n) (by linarith) (by omega) (hm.le.trans hl)
  have hlt : b^n < (b+1)^n := pow_lt_pow_left₀ (by linarith) hb.le (by omega)
  exact ⟨ι, inst, dec, hc, f, a, c, hac, hp, he, hr, ha, hlt.trans_le hf⟩

#print axioms weaken
#print axioms block_lower
#print axioms all_sizes
#print axioms beats_base
#print axioms superexponential
end SingletonRatio
