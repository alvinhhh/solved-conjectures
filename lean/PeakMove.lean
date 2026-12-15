import PeakBasic

/-! A mass-preserving transfer from a large coordinate, keeping a maximum fixed. -/
namespace PeakChain
open Finset
variable {ι : Type*} [Fintype ι] {a v : ι → ℕ} {h p t : ℕ}

def shift (t : ℕ) (v : ι → ℕ) (j : ι) := v j + t

theorem shift_mass (a v : ι → ℕ) (t : ℕ) :
    mass a (shift t v) = mass a v + total a * t := by
  simp only [mass, shift, total, Nat.mul_add, sum_add_distrib, sum_mul]

omit [Fintype ι] in
theorem shift_link {u : ι → ℕ} (e : Link h u v) (t : ℕ) :
    Link h (shift t u) (shift t v) := by
  obtain ⟨i,hi⟩ := e
  refine ⟨i, fun j => ?_⟩
  have := hi j
  unfold shift
  omega

theorem small_term (a : ι → ℕ) (i : ι) : a i ≤ total a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem big_peak {b : ℕ} (hv : total a * b < mass a v) :
    ∃ i, b < v i := by
  by_contra! h
  refine (not_le_of_gt hv) ?_
  unfold mass total
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

variable [DecidableEq ι]

def raiseAt (i : ι) (d : ℕ) (v : ι → ℕ) (j : ι) := v j + if j = i then d else 0

theorem raise_mass (a v : ι → ℕ) (i : ι) (d : ℕ) :
    mass a (raiseAt i d v) = mass a v + a i * d := by
  simp [mass,raiseAt,Nat.mul_add,sum_add_distrib]

omit [Fintype ι] in
theorem remove_mass (v : ι → ℕ) (i : ι) (d : ℕ) (hd : d ≤ v i) :
    ∃ u, raiseAt i d u = v := by
  refine ⟨fun j => if j = i then v j - d else v j, ?_⟩
  funext j
  by_cases e : j = i
  · subst j; simp [raiseAt, Nat.sub_add_cancel hd]
  · simp [raiseAt,e]

/-- Spend at most p units at j to fill every coordinate below t.
    Neither the height nor the maximizing coordinate i changes. -/
theorem fill (ha : ∀ i, 0 < a i) (hp : total a * t = p) (i j : ι)
    (e : j ≠ i) (hj : 2*p ≤ v j) (hi : ∀ k, v k ≤ v i) :
    ∃ y, mass a y = mass a v ∧ (∀ k, t ≤ y k) ∧ Link h v y := by
  let q := fun k => if v k < t then t else 0
  let d := mass a q
  have hd : d ≤ p := by
    rw [← hp]
    unfold d mass total
    rw [sum_mul]
    exact sum_le_sum fun k _ => Nat.mul_le_mul_left _ (by unfold q; split <;> omega)
  have ht : t ≤ a j * t := Nat.le_mul_of_pos_left _ (ha j)
  have hb : a j * t ≤ p := (Nat.mul_le_mul_right _ (small_term a j)).trans_eq hp
  obtain ⟨u,hu⟩ := remove_mass v j d (by omega)
  let y := fun k => u k + a j * q k
  have hc (k : ι) : t ≤ y k ∧ y k ≤ v i := by
    have hk := hi k
    have hk' := hi j
    have he : u k + (if k = j then d else 0) = v k := congrFun hu k
    dsimp only [y,q]
    by_cases hh : v k < t
    · rw [ite_eq_left hh]; omega
    · rw [ite_eq_right hh, Nat.mul_zero]
      split at he <;> first | omega | subst k; omega
  have hy : y i = v i := by
    have he : u i + (if i = j then d else 0) = v i := congrFun hu i
    rw [ite_eq_right (Ne.symm e)] at he
    have := hi j
    simp [y,q, show ¬ v i < t by omega, show u i = v i by omega]
  refine ⟨y, ?_, fun k => (hc k).1, i, fun k => ?_⟩
  · have hu' := raise_mass a u j d
    rw [hu] at hu'
    rw [hu']
    change (∑ k, a k * (u k + a j * q k)) = mass a u + a j * mass a q
    simp only [mass, Nat.mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    ring
  · have := (hc k).2
    have := hi k
    omega

end PeakChain
