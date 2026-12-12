import ScaleFacts
import ShiftFacts

open Finset TernaryWitness
open TernarySlice (countTarget)
open scoped Classical
universe u
namespace JohnsonRavi

/-- Uniform induction predicate. No size restriction on the second set. -/
def AtSize (N : ℕ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V],
    Fintype.card V = N → ∀ (A B : Finset V) (d L : ℕ), L = 3^d →
      L < A.card → A.card ≤ 3*L → (countTarget L A.card B.card : ℝ) ≤ loss A B

variable {V : Type u} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]
variable {d q L : ℕ}

omit [DecidableEq V] in
/-- The ambient order is a multiple of the period. If strictly larger it
is at least three periods. -/
theorem ambient (he : L = 3^d) (hs : L < Fintype.card V) :
    3*L ∣ Fintype.card V ∧ (Fintype.card V = 3*L ∨ 9*L ≤ Fintype.card V) := by
  let n := Module.finrank (ZMod 3) V
  have hc : Fintype.card V = 3^n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hd : d < n := by
    rw [hc,he] at hs
    exact lt_of_not_ge fun h => hs.not_ge (Nat.pow_le_pow_right (by decide) h)
  have hp : 3*L = 3^(d+1) := by rw [he,pow_succ,mul_comm]
  rw [hc]
  refine ⟨hp.symm ▸ Nat.pow_dvd_pow 3 hd, ?_⟩
  rcases (show d+1 ≤ n from hd).eq_or_lt with h | h
  · exact Or.inl (by rw [hp,h])
  · right
    have hb : 9*L = 3^(d+1+1) := by rw [pow_succ, ← hp]; ring
    rw [hb]
    exact Nat.pow_le_pow_right (by decide) h

/-- For small B or for a single period, sum per-shift lower bounds on
omitted pairs. Complement reduction has already removed the final third. -/
theorem direct (A B : Finset V) (hL : 0 < L)
    (hs : L < A.card) (hs' : A.card ≤ 3*L)
    (ht : 2*B.card ≤ Fintype.card V)
    (hcase : B.card ≤ L ∨ Fintype.card V = 3*L) :
    (countTarget L A.card B.card : ℝ) ≤ loss A B := by
  have ht' : B.card < 3*L := by omega
  have hm : max (B.card-L) (2*B.card-3*L) = B.card-L := by omega
  rw [below_period hL hs.le hs' ht', hm]
  have hc : ((3*L-A.card : ℕ):ℝ) * ((B.card-L : ℕ):ℝ) ≤
      TernaryProjection.omitted A B := by
    by_cases hb : B.card ≤ L
    · rw [Nat.sub_eq_zero_of_le hb, Nat.cast_zero, mul_zero]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hN := hcase.resolve_left hb
    rw [← hN, ← card_compl, ← nsmul_eq_mul, ← sum_const,
      Nat.cast_sub (le_of_not_ge hb)]
    exact sum_le_sum fun v _ => top_shift B hN v
  rw [TernaryProjection.omitted_eq, projection_loss] at hc
  linarith only [hc]

/-- Feed the actual quotient pair to induction. Equality at L uses the
smaller scale and the boundary identity. -/
theorem projected_pair (A B : Finset V) (hq : q = 3^d) (he : L = 3*q)
    (ih : AtSize.{u} (Fintype.card V))
    (hs : (L:ℝ)/3 < A.card) (hs' : (A.card:ℝ) ≤ 3*L)
    (ht : (L:ℝ) < B.card) (ht' : (B.card:ℝ) ≤ 2*L) :
    TernaryProjection.projectedLoss L A.card B.card ≤ TernaryProjection.loss A B := by
  have hq' : 0 < q := by rw [hq]; positivity
  have hL : 0 < L := by omega
  have hpow : L = 3^(d+1) := by rw [he,hq,pow_succ,mul_comm]
  rw [show (L:ℝ)/3 = q by rw [he]; push_cast; ring] at hs
  have ha : q < A.card := by exact_mod_cast hs
  have ha' : A.card ≤ 3*L := by exact_mod_cast hs'
  have hb : L < B.card := by exact_mod_cast ht
  have hb' : B.card ≤ 2*L := by exact_mod_cast ht'
  rw [projection_loss]
  rcases lt_or_ge A.card L with h | h
  · rw [lower_projected hq' he ha h hb hb']
    exact ih V rfl A B d q hq ha (by omega)
  rw [TernaryProjection.projectedLoss, ite_eq_left (by exact_mod_cast h : (L:ℝ) ≤ A.card),
    ← middle_count hL h ha' hb hb']
  rcases h.eq_or_lt with e | hlt
  · have hc : countTarget L A.card B.card = countTarget q A.card B.card := by
      rw [← e, he, TernarySlice.count_boundary hq']
    rw [hc]
    exact ih V rfl A B d q hq ha (by omega)
  exact ih V rfl A B (d+1) L hpow hlt ha'

theorem projection_case (A B : Finset V) (hq : q = 3^d) (he : L = 3*q)
    (hN : 9*L ≤ Fintype.card V) (hs : L < A.card) (hs' : A.card ≤ 3*L)
    (ht : L < B.card) (ht' : B.card ≤ 2*L)
    (ih : ∀ m < Fintype.card V, AtSize.{u} m) :
    (countTarget L A.card B.card : ℝ) ≤ loss A B := by
  have hL : 0 < L := by rw [he,hq]; positivity
  rw [middle_count hL hs.le hs' ht ht', ← projection_loss]
  refine TernaryProjection.intermediate_loss A B L (by exact_mod_cast hs)
    (by exact_mod_cast hs') (by exact_mod_cast ht) (by exact_mod_cast ht')
    (by exact_mod_cast hN) ?_
  intro v _ hv
  exact projected_pair _ _ hq he (ih _ hv)

end JohnsonRavi
