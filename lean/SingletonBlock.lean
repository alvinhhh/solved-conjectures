import SingletonForce

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

/-- The two named coordinates are distinct, and the marked one is normalized. -/
def Pinned (n : ℕ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = n ∧
    ∃ (x : ι → ℝ) (a b : ι), a ≠ b ∧ x a = -1 ∧ Pins x a ∧ r ≤ |x b|

def Witness (n : ℕ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = n ∧
    ∃ (f : Finset ι → ℝ) (a b : ι), a ≠ b ∧ Poly f ∧ Extreme f ∧ Reduced f a ∧
      f {a} = 1 ∧ r ≤ f {b} / f {a}

theorem to_witness {n : ℕ} {r : ℝ} (h : Pinned n r) : Witness n r := by
  classical
  obtain ⟨ι, inst, hc, x, a, b, hab, ha, hp, hb⟩ := h
  refine ⟨ι, inst, inferInstance, hc, rank x, a, b, hab, rank_poly x, extreme_rank ha hp,
    reduced_rank ha hp, marker ha, ?_⟩
  rwa [marker ha, div_one, singleton_rank ha hp]

theorem pad_one {n : ℕ} {r : ℝ} (h : Pinned n r) : Pinned (n+1) r := by
  obtain ⟨ι, inst, hc, x, a, b, hab, ha, hp, hb⟩ := h
  refine ⟨Option ι, inferInstance, by simp [hc], extend x 0, some a, some b,
    by simpa using hab, ha, ?_, hb⟩
  intro z hz i
  cases i with
  | none =>
    have h0 := hz {none} (by simp [wt, extend])
    simpa [wt, extend] using h0
  | some i =>
    apply hp (fun j => z (some j)) _ i
    intro S he
    rw [← lift_sum]
    apply hz
    rw [lift_sum]
    exact he

theorem pad {m n : ℕ} {r : ℝ} (h : Pinned m r) (hm : m ≤ n) : Pinned n r := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact pad_one ih

theorem block (s k : ℕ) (hk : 2^s = k+3) :
    Pinned (2*(k+3)) ((((k : ℝ)+3)/4)^k) := by
  obtain ⟨α, inst, dec, hc, H, e, ht⟩ := signs s
  have ha := hc.trans hk
  obtain ⟨C, hd⟩ := incidence ht ha
  obtain ⟨t, y, x, hs, hx⟩ := system_one hd
  refine ⟨Option (Space α k), inferInstance, ?_, extend (pack t y x) (-1),
    none, some (some (.inr (Fin.last k))), by simp, rfl, force_chain hd hs, ?_⟩
  · simp [Space, Fintype.card_sum, ha]
    omega
  · change _ ≤ |x (Fin.last k)|
    rw [hx]
    exact le_abs_self _

#print axioms Pinned
#print axioms Witness
#print axioms to_witness
#print axioms pad_one
#print axioms pad
#print axioms block
end SingletonRatio
