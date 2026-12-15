import ToeplitzParity

/-! Extract signed relations directly from a single Toeplitz tape. -/
namespace ToeplitzBits.Layers
open Finset
variable {h W : ℕ} {I : Type*}

def readColumn (u : ℤ → Bool) (c : Fin W) (j : Fin h) : ℤ :=
  (u ((j.val : ℤ) - c.val)).toNat

/-- A column may first be restricted to a block of rows by zeroing
the coefficients of the other rows in the common transformation. -/
def extract (u : ℤ → Bool) (L : I → Fin h → ℤ) (c : Fin W) (i : I) : ℤ :=
  ∑ j, L i j * readColumn u c j

private theorem raw_zero {u : ℤ → Bool} {x y : Fin W → Bool}
    (eq : response h W u x = response h W u y) (j : Fin h) :
    ∑ c, ((x c).toNat - (y c).toNat : ℤ) * readColumn u c j = 0 := by
  have hj := congrFun eq j
  unfold response at hj
  have hv : (∑ c, readColumn u c j * ((x c).toNat : ℤ)) =
      ∑ c, readColumn u c j * ((y c).toNat : ℤ) := by
    unfold readColumn
    exact_mod_cast hj
  simp_rw [sub_mul, sum_sub_distrib]
  rw [show (∑ c, ((x c).toNat : ℤ) * readColumn u c j) =
      ∑ c, readColumn u c j * ((x c).toNat : ℤ) from
    sum_congr rfl fun _ _ => mul_comm _ _, hv]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => mul_comm _ _)

theorem determined {S : Finset (Fin W)} {lev : Fin W → ℕ} {D : Fin W → I → ℤ}
    {u : ℤ → Bool} (L : I → Fin h → ℤ) {q : ℤ} (hq : q ≠ 0)
    (hD : Independent S lev D)
    (eq : ∀ c ∈ S, ∀ i, 2^lev c * extract u L c i = q * D c i)
    (x y : Fin W → Bool) (same : response h W u x = response h W u y)
    (outside : ∀ c, c ∉ S → x c = y c) : x = y := by
  let A := univ.filter fun c => x c ≠ y c
  let sign := fun c => ((x c).toNat - (y c).toNat : ℤ)
  have sub : A ⊆ S := by
    intro c hc
    exact Classical.byContradiction fun h => (mem_filter.mp hc).2 (outside c h)
  have hs : ∀ c ∈ A, sign c = 1 ∨ sign c = -1 := by
    intro c hc
    have hne := (mem_filter.mp hc).2
    dsimp [sign]
    revert hne
    cases x c <;> cases y c <;> norm_num
  have hz : ∀ i, ∑ c ∈ A, sign c * extract u L c i = 0 := by
    intro i
    calc
      _ = ∑ c, sign c * extract u L c i := by
        apply sum_subset (subset_univ A)
        intro c _ hc
        have e : x c = y c := by simpa [A] using hc
        simp [sign,e]
      _ = ∑ j, L i j * (∑ c, sign c * readColumn u c j) := by
        simp_rw [extract, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by simp [sign, raw_zero same]
  have empty := extracted_separation hD sub sign hs (extract u L) hq eq hz
  funext c
  by_contra ne
  have hc : c ∈ A := mem_filter.mpr ⟨mem_univ _,ne⟩
  simp [empty] at hc

theorem entropy_bound {S : Finset (Fin W)} {lev : Fin W → ℕ} {D : Fin W → I → ℤ}
    {u : ℤ → Bool} (L : I → Fin h → ℤ) {q : ℤ} (hq : q ≠ 0)
    (hD : Independent S lev D)
    (eq : ∀ c ∈ S, ∀ i, 2^lev c * extract u L c i = q * D c i) :
    (∀ x, (fiber (response h W u) x).card ≤ 2^(W - S.card)) ∧
    (S.card : ℝ) ≤ entropy (response h W u) := by
  have det := determined L hq hD eq
  exact ⟨fiber_bound _ S det, entropy_lower _ S det⟩

end ToeplitzBits.Layers

#print axioms ToeplitzBits.Layers.readColumn
#print axioms ToeplitzBits.Layers.extract
#print axioms ToeplitzBits.Layers.determined
#print axioms ToeplitzBits.Layers.entropy_bound
