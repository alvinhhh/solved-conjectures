import BurnsDraws
import BurnsPeak

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CommitteePeak
open Finset

/-- Average over an independent uniform query with k distinct points. -/
def randomHit (k n : ℕ) : ℝ :=
  (∑ Q ∈ powersetCard k (univ : Finset (Fin 12)), hit k n Q) /
    ((powersetCard k (univ : Finset (Fin 12))).card : ℝ)

theorem randomHit_eq {k : ℕ} (hk : k ≤ 12) {p : ℕ → ℝ}
    (h : ∀ n : ℕ, ∀ {Q : Finset (Fin 12)}, Q.card = k → hit k n Q = p n) :
    randomHit k = p := by
  funext n
  let A := powersetCard k (univ : Finset (Fin 12))
  have ha : 0 < A.card := by
    unfold A
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast ha
  have he : (∑ Q ∈ A, hit k n Q) = ∑ _Q ∈ A, p n :=
    sum_congr rfl fun _ hQ => h n (mem_powersetCard.mp hQ).2
  change (∑ Q ∈ A, hit k n Q) / (A.card : ℝ) = p n
  rw [he, sum_const, nsmul_eq_mul, div_eq_iff hp.ne', mul_comm]

theorem model_one : randomHit 1 = one :=
  randomHit_eq (by decide : 1 ≤ 12) hit_one

theorem model_two : randomHit 2 = two :=
  randomHit_eq (by decide : 2 ≤ 12) hit_two

/-- The two integer peaks and the strict reversal for every competing load. -/
theorem integer_reversal :
    UniquePeak (randomHit 1) 8 ∧ UniquePeak (randomHit 2) 4 ∧
    bits (randomHit 2) 4 < bits (randomHit 1) 8 ∧
    ∀ n : ℕ, 1 ≤ n → bits (randomHit 2) n < bits (randomHit 1) 8 := by
  rw [model_one, model_two]
  exact twelve

#print axioms randomHit
#print axioms randomHit_eq
#print axioms model_one
#print axioms model_two
#print axioms integer_reversal

end CommitteePeak
