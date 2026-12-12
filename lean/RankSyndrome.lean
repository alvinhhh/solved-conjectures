import RankInverseDefs
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.ByContra

noncomputable section
open Classical

namespace RankKernel

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]

private def projectiveVector : Option (Projectivization F V × Fˣ) → V
  | none => 0
  | some (p, a) => (a : F) • p.rep

private theorem projectiveVector_bijective :
    Function.Bijective (projectiveVector (F := F) (V := V)) := by
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some p =>
        exfalso
        exact (smul_ne_zero (Units.ne_zero p.2) p.1.rep_nonzero) h.symm
    | some p =>
      cases y with
      | none =>
        exfalso
        exact (smul_ne_zero (Units.ne_zero p.2) p.1.rep_nonzero) h
      | some q =>
        change (p.2 : F) • p.1.rep = (q.2 : F) • q.1.rep at h
        have hpq : p.1 = q.1 := by
          rw [← p.1.mk_rep, ← q.1.mk_rep,
            Projectivization.mk_eq_mk_iff F]
          refine ⟨p.2⁻¹ * q.2, ?_⟩
          change ((p.2⁻¹ * q.2 : Fˣ) : F) • q.1.rep = p.1.rep
          simp only [Units.val_mul, mul_smul]
          rw [← h]
          simp [smul_smul]
        have ha : p.2 = q.2 := by
          apply Units.ext
          exact smul_left_injective F q.1.rep_nonzero (by simpa [hpq] using h)
        exact congrArg some (Prod.ext hpq ha)
  · intro v
    by_cases hv : v = 0
    · exact ⟨none, hv.symm⟩
    · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      refine ⟨some (Projectivization.mk F v hv, a⁻¹), ?_⟩
      change (a⁻¹ : Fˣ) • (Projectivization.mk F v hv).rep = v
      rw [← ha, inv_smul_smul]

private def oneError : Option (J × Fˣ) → J → F
  | none => 0
  | some (j, a) => Pi.single j (a : F)

private theorem oneError_sparse (e : Option (J × Fˣ)) :
    ∀ i j, oneError e i ≠ 0 → oneError e j ≠ 0 → i = j := by
  cases e with
  | none => simp [oneError]
  | some p =>
    intro i j hi hj
    have hi' : i = p.1 := by
      by_contra h
      exact hi (Pi.single_eq_of_ne h _)
    have hj' : j = p.1 := by
      by_contra h
      exact hj (Pi.single_eq_of_ne h _)
    exact hi'.trans hj'.symm

private theorem sparse_oneError (w : J → F)
    (hw : ∀ i j, w i ≠ 0 → w j ≠ 0 → i = j) :
    ∃ e : Option (J × Fˣ), oneError e = w := by
  by_cases hz : w = 0
  · exact ⟨none, hz.symm⟩
  · have hi : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i, hi⟩ := hi
    refine ⟨some (i, Units.mk0 (w i) hi), ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simp [oneError]
    · have hj : w j = 0 := by
        by_contra hj
        exact hji (hw j i hj hi)
      simp [oneError, Pi.single_eq_of_ne hji, hj]

private theorem syndromes_of_error_bijective {I : Type*} [Fintype (I → F)]
    (P : (J → F) →ₗ[F] (I → F))
    (hP : Function.Bijective (fun e : Option (J × Fˣ) => P (oneError e))) :
    Syndromes P := by
  intro y z
  obtain ⟨e, he⟩ := hP.2 (z - P y)
  change P (oneError e) = z - P y at he
  refine ⟨y + oneError e, ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, he, add_comm, sub_add_cancel]
  · intro i j hi hj
    apply oneError_sparse e i j
    · intro hz
      exact hi (by simp [hz])
    · intro hz
      exact hj (by simp [hz])
  · intro c hc
    obtain ⟨e', he'⟩ := sparse_oneError (c - y) (by
      intro i j hi hj
      apply hc.2 i j
      · simpa [sub_eq_zero, eq_comm] using hi
      · simpa [sub_eq_zero, eq_comm] using hj)
    have heq : e' = e := hP.1 (by
      change P (oneError e') = P (oneError e)
      rw [he', map_sub, hc.1, he])
    rw [heq] at he'
    exact (eq_add_of_sub_eq he'.symm).trans (add_comm _ _)

private def columnMap [Fintype J] (v : J → V) : (J → F) →ₗ[F] V :=
  (LinearEquiv.piRing F V J F).symm v

private theorem columnMap_oneError [Fintype J] (v : J → V)
    (e : Option (J × Fˣ)) :
    columnMap v (oneError e) =
      match e with
      | none => 0
      | some (j, a) => (a : F) • v j := by
  cases e with
  | none => simp [oneError]
  | some p =>
    simp [columnMap, oneError, LinearEquiv.piRing_symm_apply, Pi.single_apply]

/-- A parity-check map with one column for each one-dimensional subspace. -/
theorem syndrome_exists (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ∃ t : ℕ, 1 + t * (Fintype.card F - 1) = Fintype.card F ^ d ∧
      ∃ P : (Fin t → F) →ₗ[F] (Fin d → F), Syndromes P := by
  let J := Projectivization F (Fin d → F)
  let : Fintype J := Fintype.ofFinite J
  let t := Fintype.card J
  let e : Fin t ≃ J := (Fintype.equivFin J).symm
  let v : Fin t → Fin d → F := fun i => (e i).rep
  let P : (Fin t → F) →ₗ[F] (Fin d → F) := columnMap v
  refine ⟨t, ?_, P, syndromes_of_error_bijective P ?_⟩
  · have hc := Fintype.card_congr
      (Equiv.ofBijective (projectiveVector (F := F) (V := Fin d → F))
        projectiveVector_bijective)
    simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_units,
      Fintype.card_fun, Fintype.card_fin, Nat.add_comm] using hc
  · let E : Option (Fin t × Fˣ) ≃ Option (J × Fˣ) :=
      Equiv.optionCongr (Equiv.prodCongr e (Equiv.refl Fˣ))
    have hf : (fun x : Option (Fin t × Fˣ) => P (oneError x)) =
        fun x => projectiveVector (E x) := by
      funext x
      cases x with
      | none => simp [P, columnMap_oneError, projectiveVector, E]
      | some p => simp [P, columnMap_oneError, projectiveVector, E, v]
    rw [hf]
    exact projectiveVector_bijective.comp E.bijective

end RankKernel
