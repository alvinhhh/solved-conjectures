import FarDistance

/-! A discrete bound on doubling weights, with no real logarithms. -/
namespace FarBasis
open Finset
variable {α : Type*}

def mass (E : Finset α) (m : ℕ → α → ℕ) (s : ℕ) :=
  ∑ e ∈ E, 2 ^ m s e

private theorem block (W : ℕ → ℕ) {u a : ℕ} (hu : 0 < u)
    (step : ∀ t < a + u, 2*u*W (t+1) ≤ (2*u+1)*W t)
    (mono : ∀ t ≤ a+u, W t ≤ W (a+u)) : W (a+u) ≤ 2*W a := by
  have bound : ∀ d ≤ u, 2*u*W (a+d) ≤ 2*u*W a + d*W (a+u) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have hh := step (a+d) (by omega)
      have hm := mono (a+d) (by omega)
      rw [← Nat.add_assoc]
      nlinarith only [hh,hm,ih (by omega)]
  exact Nat.le_of_mul_le_mul_left (by nlinarith only [bound u le_rfl]) hu

/-- At the end of 2uL light rounds, each element was used fewer than
3L times. The hypotheses concern the cumulative counts and the total
extra weight paid for a single round. -/
theorem sparse (E : Finset α) (m : ℕ → α → ℕ) {L u : ℕ} (hu : 0 < u)
    (size : E.card < 2^L) (start : ∀ e ∈ E, m 0 e = 0)
    (inc : ∀ e ∈ E, Monotone (fun t => m t e))
    (light : ∀ t < u*(2*L), 2*u*(mass E m (t+1) - mass E m t) ≤ mass E m t) :
    ∀ e ∈ E, m (u*(2*L)) e < 3*L := by
  have hm : Monotone (mass E m) := by
    intro a b hab
    exact sum_le_sum fun e he => Nat.pow_le_pow_right (by decide) (inc e he hab)
  have hb : ∀ j ≤ 2*L, mass E m (u*j) ≤ 2^j * E.card := by
    intro j
    induction j with
    | zero =>
      intro
      simp [mass, sum_congr (s₂ := E) (f := fun e => 2 ^ m 0 e) (g := fun _ => 1)
        rfl (fun e he => by rw [start e he, pow_zero])]
    | succ j ih =>
      intro hj
      have h := Nat.mul_le_mul_left u hj
      rw [Nat.mul_succ] at h ⊢
      have b := block (mass E m) (a := u*j) hu (by
        intro t ht
        have hs := light t (lt_of_lt_of_le ht h)
        rw [Nat.mul_sub] at hs
        rw [Nat.add_mul, one_mul]
        omega) (fun t ht => hm ht)
      rw [pow_succ]
      nlinarith only [b, ih (by omega)]
  intro e he
  have low : 2 ^ m (u*(2*L)) e ≤ mass E m (u*(2*L)) :=
    single_le_sum (f := fun i => 2 ^ m (u*(2*L)) i) (fun _ _ => Nat.zero_le _) he
  have high := lt_of_le_of_lt (low.trans (hb (2*L) le_rfl))
    (Nat.mul_lt_mul_of_pos_left size (by positivity))
  rw [← pow_add, show 2*L+L = 3*L by omega] at high
  exact lt_of_not_ge fun bad => high.not_ge (Nat.pow_le_pow_right (by decide) bad)

end FarBasis

#print axioms FarBasis.mass
#print axioms FarBasis.sparse
