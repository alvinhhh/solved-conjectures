import Mathlib.GroupTheory.GroupAction.Defs

/-! A complete mapping lifted from a point stabilizer by explicit representatives. -/


namespace MatrixMapping

open MulAction Function

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- The action identities include the base point. They suffice even for infinite
groups and actions with a kernel. -/
structure StabilizerData (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (o : Ω) where
  σ : Equiv.Perm Ω
  y : Ω → G
  z : Ω → G
  y_base : y o = 1
  z_base : z o = 1
  y_out : ∀ i, y i • o = i
  y_back : ∀ i, y i • i = o
  z_out : ∀ i, z i • o = σ i
  z_fix : ∀ i, z i • i = i

variable {o : Ω} (D : StabilizerData G o)

local notation "H" => stabilizer G o

/-- Recover the stabilizer entry of the input row. -/
def stabilizerPart (g : G) : H :=
  let i := g • o
  let r := g⁻¹ • D.σ i
  ⟨(D.z i)⁻¹ * g * (D.y r)⁻¹, by
    have hy : (D.y r)⁻¹ • o = r := inv_smul_eq_iff.mpr (D.y_back r).symm
    rw [mem_stabilizer_iff, mul_smul, hy, mul_smul, inv_smul_eq_iff, D.z_out]
    exact smul_inv_smul g (D.σ i)⟩

/-- Recover the same point from the input or its stabilizer entry. -/
theorem stabilizerPart_index (g : G) :
    (stabilizerPart D g : G)⁻¹ • (g • o) = g⁻¹ • D.σ (g • o) := by
  let i := g • o
  let r := g⁻¹ • D.σ i
  rw [inv_smul_eq_iff]
  change i = ((D.z i)⁻¹ * g * (D.y r)⁻¹) • r
  rw [mul_smul, inv_smul_eq_iff.mpr (D.y_out r).symm, mul_smul, eq_inv_smul_iff, D.z_fix]

/-- Column A, oriented from the input to the row coordinates. -/
def stabilizerCoordinates : G ≃ Ω × H where
  toFun g := (g • o, stabilizerPart D g)
  invFun x := D.z x.1 * (x.2 : G) * D.y ((x.2 : G)⁻¹ • x.1)
  left_inv g := by
    let i := g • o
    let r := g⁻¹ • D.σ i
    change D.z i * (stabilizerPart D g : G) * D.y ((stabilizerPart D g : G)⁻¹ • (g • o)) = g
    rw [stabilizerPart_index]
    change D.z i * ((D.z i)⁻¹ * g * (D.y r)⁻¹) * D.y r = g
    rw [mul_assoc, inv_mul_cancel_right, mul_inv_cancel_left]
  right_inv := by
    rintro ⟨i, h⟩
    let r := (h : G)⁻¹ • i
    let a := D.z i * (h : G) * D.y r
    have hi : a • o = i := by
      unfold a
      rw [mul_smul, D.y_out, mul_smul, show (h : G) • r = i from smul_inv_smul _ _, D.z_fix]
    have hr : a⁻¹ • D.σ i = r := by
      rw [inv_smul_eq_iff]
      unfold a
      rw [mul_smul, D.y_back, mul_smul, mem_stabilizer_iff.mp h.property, D.z_out]
    apply Prod.ext hi
    apply Subtype.ext
    change (D.z (a • o))⁻¹ * a * (D.y (a⁻¹ • D.σ (a • o)))⁻¹ = (h : G)
    rw [hi, hr]
    unfold a
    rw [← mul_assoc, mul_inv_cancel_right, inv_mul_cancel_left]

variable (f : stabilizer G o → stabilizer G o)

/-- Evaluate with one call to the supplied stabilizer map. -/
def stabilizerLift (g : G) : G :=
  let i := g • o
  let r := g⁻¹ • D.σ i
  (D.y r)⁻¹ * (f (stabilizerPart D g) : G)

/-- The lift agrees with the original map at the base point stabilizer. -/
theorem stabilizerLift_stabilizer (h : H) : stabilizerLift D f h = (f h : G) := by
  have ho : (h : G) • o = o := mem_stabilizer_iff.mp h.property
  have hσ : D.σ o = o := by rw [← D.z_out, D.z_base, one_smul]
  have hr : (h : G)⁻¹ • D.σ ((h : G) • o) = o := by
    rw [ho, hσ, inv_smul_eq_iff, ho]
  have hh : stabilizerPart D h = h := by
    apply Subtype.ext
    change (D.z ((h : G) • o))⁻¹ * (h : G) * (D.y ((h : G)⁻¹ • D.σ ((h : G) • o)))⁻¹ = _
    rw [hr, ho, D.y_base, D.z_base, inv_one, one_mul, mul_one]
  unfold stabilizerLift
  dsimp only
  rw [hr, D.y_base, inv_one, one_mul, hh]

/-- Both output columns use a transversal and a permutation of the stabilizer. -/
private theorem column_bijective (t : Ω → G) (ht : Bijective fun i => t i • o)
    (p : H → H) (hp : Bijective p) :
    Bijective (fun x : Ω × H => t x.1 * (p x.2 : G)) := by
  have point (i : Ω) (h : H) : (t i * (p h : G)) • o = t i • o := by
    rw [mul_smul, mem_stabilizer_iff.mp (p h).property]
  constructor
  · rintro ⟨i, h⟩ ⟨j, k⟩ (he : t i * (p h : G) = t j * (p k : G))
    have hij : i = j := ht.1 ((point i h).symm.trans
      ((congrArg (fun g : G => g • o) he).trans (point j k)))
    subst j
    exact Prod.ext rfl (hp.1 (Subtype.ext (mul_left_cancel he)))
  · intro g
    obtain ⟨i, hi⟩ := ht.2 (g • o)
    have hm : (t i)⁻¹ * g ∈ H := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact hi.symm
    obtain ⟨h, hh⟩ := hp.2 ⟨_, hm⟩
    refine ⟨(i, h), ?_⟩
    change t i * (p h : G) = g
    rw [hh]
    exact mul_inv_cancel_left _ _

/-- Reindex the rows by the recovered point of column B. -/
private def reindex (G : Type*) [Group G] [MulAction G Ω] (o : Ω) :
    (Ω × stabilizer G o) ≃ (Ω × stabilizer G o) where
  toFun x := ((x.2 : G)⁻¹ • x.1, x.2)
  invFun x := ((x.2 : G) • x.1, x.2)
  left_inv _ := Prod.ext (smul_inv_smul _ _) rfl
  right_inv _ := Prod.ext (inv_smul_smul _ _) rfl

/-- The lifted map and its pointwise left product are both permutations. -/
theorem stabilizerLift_complete (hf : Bijective f)
    (hp : Bijective fun h => h * f h) :
    Bijective (stabilizerLift D f) ∧ Bijective (fun g => g * stabilizerLift D f g) := by
  have hy : Bijective (fun i => (D.y i)⁻¹ • o) := by
    have he : (fun i => (D.y i)⁻¹ • o) = id :=
      funext fun i => inv_smul_eq_iff.mpr (D.y_back i).symm
    rw [he]
    exact bijective_id
  have hz : Bijective (fun i => D.z i • o) := by
    rw [funext D.z_out]
    exact D.σ.bijective
  constructor
  · have hb := (column_bijective (fun i => (D.y i)⁻¹) hy f hf).comp
      ((reindex G o).bijective.comp (stabilizerCoordinates D).bijective)
    have he : stabilizerLift D f = (fun x : Ω × H => (D.y x.1)⁻¹ * (f x.2 : G)) ∘
        (reindex G o ∘ stabilizerCoordinates D) := by
      funext g
      change (D.y (g⁻¹ • D.σ (g • o)))⁻¹ * (f (stabilizerPart D g) : G) =
        (D.y ((stabilizerPart D g : G)⁻¹ • (g • o)))⁻¹ * (f (stabilizerPart D g) : G)
      rw [stabilizerPart_index]
    exact he.symm ▸ hb
  · have hc := (column_bijective D.z hz (fun h => h * f h) hp).comp
      (stabilizerCoordinates D).bijective
    have he : (fun g => g * stabilizerLift D f g) =
        (fun x : Ω × H => D.z x.1 * ((x.2 * f x.2 : H) : G)) ∘ stabilizerCoordinates D := by
      funext g
      let i := g • o
      let r := g⁻¹ • D.σ i
      let h := stabilizerPart D g
      change g * ((D.y r)⁻¹ * (f h : G)) =
        D.z i * (((D.z i)⁻¹ * g * (D.y r)⁻¹) * (f h : G))
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left]
    exact he.symm ▸ hc

end MatrixMapping

#print axioms MatrixMapping.stabilizerPart_index
#print axioms MatrixMapping.stabilizerLift_stabilizer
#print axioms MatrixMapping.stabilizerLift_complete

#print axioms MatrixMapping.StabilizerData
#print axioms MatrixMapping.stabilizerPart
#print axioms MatrixMapping.stabilizerCoordinates
#print axioms MatrixMapping.stabilizerLift
