import ExpressTree

namespace ExpressPath
open Finset
variable {jump g : ℕ → ℕ} {J D : ℕ}

/-- The two unused pointers at a gateway and its predecessor implement
the short move and the phase-dependent long move, respectively. -/
structure Gates (jump g : ℕ → ℕ) (D J : ℕ) : Prop where
  positive : 0 < D
  enough : J ≤ 2^D
  inc : StrictMono g
  short : ∀ j, j+1 < J → jump (g (j+1)) = g j
  long : ∀ j i, j < J → j = i+1+D*2^(j%D) →
    g i < g j - 1 ∧ jump (g j - 1) = g i

theorem small_moves (G : Gates jump g D J) {k j : ℕ} (le : k ≤ j) (lt : j < J) :
    Route jump (g j) (g k) (j-k) := by
  induction j, le using Nat.le_induction with
  | base => simpa using Route.stay (jump := jump) (g k)
  | succ j h ih =>
    have e := Route.skip (G.inc (Nat.lt_succ_self j)) (G.short j lt)
    exact (e.join (ih (by omega))).relax (by omega)

def weight (q i : ℕ) := q / 2^i % 2 * 2^i

private theorem partial_digits (q m : ℕ) :
    (∑ i ∈ range m, weight q i) + q / 2^m * 2^m = q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, weight, pow_succ, ← Nat.div_div_eq_div_mul]
    have hl := Nat.mod_add_div (q / 2^m) 2
    calc
      _ = (∑ i ∈ range m, weight q i) +
        (q / 2^m % 2 + 2 * (q / 2^m / 2)) * 2^m := by ring
      _ = q := by rw [hl,ih]

def toll (D q i : ℕ) := weight q (i%D)

def stop (D q k m : ℕ) := k + m + D * ∑ i ∈ range m, toll D q (k+1+i)

theorem one_round (k : ℕ) {q : ℕ} (hq : q < 2^D) : stop D q k D = k + D + D*q := by
  have per : (∑ i ∈ range (k+1), toll D q (D+i)) =
      ∑ i ∈ range (k+1), toll D q i := by
    exact sum_congr rfl fun i _ => by simp [toll]
  have base : (∑ i ∈ range D, toll D q i) = q := by
    have h := partial_digits q D
    rw [Nat.div_eq_of_lt hq,zero_mul,add_zero] at h
    exact (sum_congr rfl fun i hi => by
      rw [toll,Nat.mod_eq_of_lt (mem_range.mp hi)] : (∑ i ∈ range D, toll D q i) =
      ∑ i ∈ range D, weight q i).trans h
  have e := sum_range_add (toll D q) (k+1) D
  rw [Nat.add_comm (k+1),sum_range_add,per,base] at e
  have h : (∑ i ∈ range D, toll D q (k+1+i)) = q := by omega
  unfold stop
  rw [h]

private theorem stop_next (D q k m : ℕ) :
    stop D q k (m+1) = stop D q k m + 1 ∨
    stop D q k (m+1) = stop D q k m + 1 + D * 2^(stop D q k (m+1) % D) := by
  have e : stop D q k (m+1) = stop D q k m + 1 + D*toll D q (k+1+m) := by
    unfold stop
    rw [sum_range_succ]
    ring
  have he : stop D q k (m+1) % D = (k+1+m) % D := by
    rw [stop, Nat.add_mul_mod_self_left, show k + (m+1) = k+1+m by omega]
  rw [he]
  unfold toll weight at e
  rcases (show q / 2^((k+1+m)%D) % 2 = 0 ∨ q / 2^((k+1+m)%D) % 2 = 1 by omega) with h|h
  · left; simpa [h] using e
  · right; simpa [h] using e

theorem phase_route (G : Gates jump g D J) (q k m : ℕ) (endpt : stop D q k m < J) :
    Route jump (g (stop D q k m)) (g k) (2*m) := by
  induction m with
  | zero => simpa [stop] using Route.stay (jump := jump) (g k)
  | succ m ih =>
    rcases stop_next D q k m with e | e
    · rw [e] at endpt ⊢
      have s := Route.skip (G.inc (Nat.lt_succ_self _)) (G.short _ endpt)
      exact (s.join (ih (by omega))).relax (by omega)
    · obtain ⟨lt,eq⟩ := G.long _ _ endpt e
      have l := Route.skip lt eq
      have s := Route.pred (jump := jump) (g (stop D q k (m+1))-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ g (stop D q k (m+1)))] at s
      exact ((s.join l).join (ih (by omega))).relax (by omega)

theorem local_route (G : Gates jump g D J) {j k : ℕ} (lt : j < J) (le : k ≤ j) :
    Route jump (g j) (g k) (4*D) := by
  by_cases h : j-k < D
  · exact (small_moves G le lt).relax (by omega)
  let q := (j-k-D)/D
  let r := (j-k-D)%D
  have hr : r < D := Nat.mod_lt _ G.positive
  have hq : q < 2^D := lt_of_le_of_lt (Nat.div_le_self _ _) (by have := G.enough; omega)
  have eq : stop D q (k+r) D = j := by
    rw [one_round _ hq]
    have e : r + D*q = j-k-D := Nat.mod_add_div _ _
    omega
  have hpath := phase_route G q (k+r) D (by omega)
  rw [eq] at hpath
  exact (hpath.join (small_moves G (Nat.le_add_right k r) (by omega))).relax (by omega)

end ExpressPath

#print axioms ExpressPath.Gates
#print axioms ExpressPath.small_moves
#print axioms ExpressPath.weight
#print axioms ExpressPath.toll
#print axioms ExpressPath.stop
#print axioms ExpressPath.one_round
#print axioms ExpressPath.phase_route
#print axioms ExpressPath.local_route
