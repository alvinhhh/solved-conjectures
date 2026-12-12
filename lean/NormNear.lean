import NormBasic

namespace InfinityGap
open Finset
variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {a c p x B : ℕ}

private theorem mass_split {y z t : ι → ℕ} (h : ∀ i, y i + z i = t i) :
    mass w y + mass w z = mass w t := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← Nat.mul_add, h i]

private theorem shortage {u : ℕ} {z : ι → ℕ}
    (hu : u ≤ p) (hz : ∀ i, z i ≤ p) (he : a*u + mass w z = x)
    (hx : (a + size w)*p ≤ x + B) :
    a*(p-u) + mass w (fun i => p-z i) ≤ B := by
  have hsum : mass w z + mass w (fun i => p-z i) = size w * p := by
    calc
      _ = mass w (fun _ => p) := mass_split fun i => Nat.add_sub_of_le (hz i)
      _ = _ := by unfold mass size; rw [sum_mul]
  have hu' : a*u + a*(p-u) = a*p := by rw [← Nat.mul_add, Nat.add_sub_of_le hu]
  rw [Nat.add_mul] at hx
  omega

private theorem next_multiple (u : ℕ) (hc : 0 < c) (hu : u ≤ p) (hb : p-u ≤ B) :
    ∃ s : ℕ, s ≤ B+1 ∧ p < u+s*c ∧ u+s*c ≤ p+c := by
  refine ⟨(p-u)/c + 1, Nat.succ_le_succ ((Nat.div_le_self _ _).trans hb), ?_⟩
  have hd := Nat.div_add_mod (p-u) c
  have hm := Nat.mod_lt (p-u) hc
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((p-u)/c) c]
  omega

theorem near (ha : 0 < a) (hw : ∀ i, a < w i) (hc : 0 < c) (v : ι → ℕ)
    (hv : mass w v = a*c) (hp : B + (B+1)*c ≤ p) (hx : (a + size w)*p ≤ x + B)
    (h : HasLength a w x p) : ∃ r : ℕ, p < r ∧ r ≤ p+c ∧ HasLength a w x r := by
  obtain ⟨u, z, he, hu, hz, _⟩ := h
  have hb := shortage hu hz he hx
  have hbu : p-u ≤ B := by
    have := Nat.mul_le_mul_right (p-u) ha
    rw [Nat.one_mul] at this
    omega
  obtain ⟨s, hs, hlt, hle⟩ := next_multiple u hc hu hbu
  have hfit (i : ι) : s * v i ≤ z i := by
    have hvi : v i ≤ c := by
      apply Nat.le_of_mul_le_mul_left _ ha
      exact (Nat.mul_le_mul_right _ (hw i).le).trans ((term_le_mass w v i).trans_eq hv)
    have hzi : p-z i ≤ B := by
      have hterm : w i * (p-z i) ≤ mass w (fun j => p-z j) :=
        term_le_mass w (fun j => p-z j) i
      have := Nat.mul_le_mul_right (p-z i) (ha.trans (hw i))
      rw [Nat.one_mul] at this
      omega
    exact (Nat.mul_le_mul hs hvi).trans (by omega)
  refine ⟨u+s*c, hlt, hle, u+s*c, fun i => z i - s*v i, ?_, le_rfl,
    fun i => (Nat.sub_le _ _).trans ((hz i).trans hlt.le), Or.inl rfl⟩
  have hscale : mass w (fun i => s*v i) = s * mass w v := by
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hsplit : mass w (fun i => s*v i) + mass w (fun i => z i - s*v i) = mass w z :=
    mass_split fun i => Nat.add_sub_of_le (hfit i)
  rw [hscale, hv] at hsplit
  rw [← he, ← hsplit]
  ring

end InfinityGap
