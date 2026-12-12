import SketchLimit
import SketchExistence

/-!
# Single binary sketches as ordered column lists

The list of images of the coordinate vectors is an exact presentation of the
linear map.  It retains repetitions and zero columns.  The comparison below
uses a kernel on one output cube, shared by the two parameters.
-/

noncomputable section

namespace SketchMatrix

open SketchLimit (Bit Sketch)
open SketchExistence (Cube unitCol reach E atom)

variable {n k : ℕ}

/-- Apply a binary matrix given its ordered family of columns. -/
def combine (c : Fin n → Cube k) : Cube n →ₗ[Bit] Cube k where
  toFun z := ∑ i, z i • c i
  map_add' := by
    intro x y
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a z
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem combine_apply (c : Fin n → Cube k) (z : Cube n) :
    combine c z = ∑ i, z i • c i := rfl

@[simp] theorem combine_unitCol (c : Fin n → Cube k) (i : Fin n) :
    combine c (unitCol i) = c i := by
  simp [combine_apply, unitCol, ite_smul]

theorem combine_columns (A : Cube n →ₗ[Bit] Cube k) :
    combine (fun i => A (unitCol i)) = A := by
  apply LinearMap.ext
  intro z
  have hz : ∑ i, z i • unitCol i = z := by
    funext j
    simp [Finset.sum_apply, unitCol, mul_ite]
  rw [combine_apply]
  conv => rhs; rw [← hz, map_sum]
  simp only [map_smul]

private theorem combine_cons (c : Fin (n+1) → Cube k) (u : Bit) (z : Cube n) :
    combine c (Fin.cons u z) = combine (fun i : Fin n => c i.succ) z + u • c 0 := by
  simp only [combine_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

/-- Subset sums are exactly the image, including for deficient rank. -/
theorem mem_reach_iff (c : Fin n → Cube k) (y : Cube k) :
    y ∈ reach (List.ofFn c) ↔ ∃ z, combine c z = y := by
  induction n generalizing y with
  | zero => simp [reach, combine_apply, eq_comm]
  | succ n ih =>
    let d : Fin n → Cube k := fun i => c i.succ
    rw [List.ofFn_succ, reach, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hy | ⟨x, hx, rfl⟩)
      · obtain ⟨z, rfl⟩ := (ih d y).mp hy
        exact ⟨Fin.cons 0 z, by rw [combine_cons, zero_smul, add_zero]⟩
      · obtain ⟨z, rfl⟩ := (ih d x).mp hx
        exact ⟨Fin.cons 1 z, by rw [combine_cons, one_smul]⟩
    · rintro ⟨z, rfl⟩
      have ht := (ih d _).mpr ⟨Fin.tail z, rfl⟩
      rw [← Fin.cons_self_tail z, combine_cons]
      rcases (show ∀ u : Bit, u = 0 ∨ u = 1 by decide) (z 0) with hu | hu
      · rw [hu, zero_smul, add_zero]
        exact Or.inl ht
      · rw [hu, one_smul]
        exact Or.inr ⟨_, ht, rfl⟩

theorem reach_eq_univ_iff (c : Fin n → Cube k) :
    reach (List.ofFn c) = Finset.univ ↔ Function.Surjective (combine c) := by
  constructor
  · intro h y
    exact (mem_reach_iff c y).mp (h ▸ Finset.mem_univ y)
  · intro h
    exact Finset.eq_univ_of_forall fun y => (mem_reach_iff c y).mpr (h y)

private theorem mass_cons (p : ℝ) (u : Bit) (z : Cube n) :
    SketchLimit.mass p (Fin.cons u z : Cube (n+1)) =
      SketchLimit.bitMass p u * SketchLimit.mass p z := by
  unfold SketchLimit.mass
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The law identity is polynomial in p and needs no probability bounds. -/
theorem combine_expectation (c : Fin n → Cube k) (p : ℝ) (f : Cube k → ℝ) :
    (∑ z, SketchLimit.mass p z * f (combine c z)) = E p (List.ofFn c) f := by
  induction n generalizing f with
  | zero => simp [SketchLimit.mass, combine_apply, E]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bit)).sum_comp,
      Fintype.sum_prod_type, SketchLimit.sum_bits, List.ofFn_succ, E]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, mass_cons, combine_cons, zero_smul,
      one_smul, add_zero, mul_assoc, ← Finset.mul_sum]
    rw [ih, ih _ (fun x => f (x + c 0))]
    simp [SketchLimit.bitMass]

/-- Columns in input order, with all unused positions retained. -/
def columns (A : Sketch n k) : List (Cube k) := List.ofFn fun i => A.map (unitCol i)

@[simp] theorem columns_length (A : Sketch n k) : (columns A).length = n :=
  List.length_ofFn

@[simp] theorem columns_reach (A : Sketch n k) : reach (columns A) = Finset.univ := by
  rw [columns, reach_eq_univ_iff, combine_columns]
  exact A.onto

theorem expectation_columns (A : Sketch n k) (p : ℝ) (f : Cube k → ℝ) :
    (∑ z, SketchLimit.mass p z * f (A.map z)) = E p (columns A) f := by
  rw [columns, ← combine_expectation, combine_columns]

private theorem ofFn_cast_get (l : List (Cube k)) (hl : l.length = n) :
    (List.ofFn fun i : Fin n => l.get (i.cast hl.symm)) = l := by
  subst n
  exact List.ofFn_get l

/-- Reconstruct the full-rank map from a length-n spanning list. -/
def ofColumns (l : List (Cube k)) (hl : l.length = n) (hr : reach l = Finset.univ) :
    Sketch n k where
  map := combine fun i : Fin n => l.get (i.cast hl.symm)
  onto := by
    apply (reach_eq_univ_iff _).mp
    rwa [ofFn_cast_get]

@[simp] theorem columns_ofColumns (l : List (Cube k)) (hl : l.length = n)
    (hr : reach l = Finset.univ) : columns (ofColumns l hl hr) = l := by
  simp only [columns, ofColumns, combine_unitCol]
  exact ofFn_cast_get l hl

theorem columns_injective : Function.Injective (columns (n := n) (k := k)) := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ h
  have hmap : A = B := by
    have he := congrArg combine (List.ofFn_injective h)
    simpa only [combine_columns] using he
  cases hmap
  rfl

@[simp] theorem ofColumns_columns (A : Sketch n k) :
    ofColumns (columns A) (columns_length A) (columns_reach A) = A :=
  columns_injective (columns_ofColumns _ _ _)

/-- Full-rank sketches and ordered spanning lists of exactly n columns. -/
def columnsEquiv (n k : ℕ) :
    Sketch n k ≃ {l : List (Cube k) // l.length = n ∧ reach l = Finset.univ} where
  toFun A := ⟨columns A, columns_length A, columns_reach A⟩
  invFun l := ofColumns l.val l.property.1 l.property.2
  left_inv := ofColumns_columns
  right_inv l := Subtype.ext (columns_ofColumns l.val l.property.1 l.property.2)

theorem expectation_ofColumns (l : List (Cube k)) (hl : l.length = n)
    (hr : reach l = Finset.univ) (p : ℝ) (f : Cube k → ℝ) :
    (∑ z, SketchLimit.mass p z * f ((ofColumns l hl hr).map z)) = E p l f := by
  rw [expectation_columns, columns_ofColumns]

@[simp] theorem columns_truncation (h : k ≤ n) :
    columns (SketchLimit.truncation h) =
      SketchExistence.padded n (SketchExistence.truncation k) := by
  unfold columns SketchExistence.padded SketchExistence.truncation
  apply List.ext_getElem (by simp [Nat.add_sub_of_le h])
  intro i hi hi'
  rw [List.getElem_ofFn]
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simpa using hik), List.getElem_ofFn]
    funext j
    simp [SketchLimit.truncation_apply, unitCol, Fin.ext_iff]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hik),
      List.getElem_replicate]
    funext j
    have hij : i ≠ j.val := fun he => hik (he ▸ j.isLt)
    simp [SketchLimit.truncation_apply, unitCol, Fin.ext_iff, hij]

/-- Entrywise simulation and simulation of every real test for the same K.
No positivity assumption is needed for this finite linear identity. -/
theorem entrywise_iff_tests {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]
    (source target : List V) (K : V → V → ℝ) (p : ℝ) :
    (∀ y, SketchExistence.mass p target y = E p source (fun x => K x y)) ↔
      ∀ f : V → ℝ, E p target f = E p source (fun x => ∑ y, K x y * f y) := by
  constructor
  · intro h f
    rw [SketchExistence.expand p target, SketchExistence.weighted p source
      (fun y x => K x y) f]
    simp only [h]
  · intro h y
    simpa [SketchExistence.mass, atom, mul_ite] using h (atom y)

/-- One common stochastic kernel between the two single-sketch noise laws. -/
def Dominates (p q : ℝ) (A B : Sketch n k) : Prop :=
  ∃ K : Cube k → Cube k → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ r ∈ ({p, q} : Set ℝ), ∀ f : Cube k → ℝ,
      (∑ z, SketchLimit.mass r z * f (B.map z)) =
        ∑ z, SketchLimit.mass r z * ∑ y, K (A.map z) y * f y

theorem dominates_iff (p q : ℝ) (A B : Sketch n k) :
    Dominates p q A B ↔ SketchExistence.Dominates p q (columns A) (columns B) := by
  have he (r : ℝ) (K : Cube k → Cube k → ℝ) (f : Cube k → ℝ) :
      (∑ z, SketchLimit.mass r z * ∑ y, K (A.map z) y * f y) =
        E r (columns A) (fun x => ∑ y, K x y * f y) :=
    expectation_columns A r (fun x => ∑ y, K x y * f y)
  simp only [Dominates, SketchExistence.Dominates, Set.mem_insert_iff,
    Set.mem_singleton_iff, entrywise_iff_tests, he, expectation_columns]

/-- The source law for coordinate projection is the k-bit product law.
The right side is ready to use with a lift to two observations. -/
theorem padded_dominates_iff (h : k ≤ n) (p q : ℝ) (B : Sketch n k) :
    SketchExistence.Dominates p q (SketchExistence.padded n (SketchExistence.truncation k))
      (columns B) ↔
    ∃ K : Cube k → Cube k → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      ∀ r ∈ ({p, q} : Set ℝ), ∀ f : Cube k → ℝ,
        (∑ z, SketchLimit.mass r z * f (B.map z)) =
          ∑ x, SketchLimit.mass r x * ∑ y, K x y * f y := by
  rw [← columns_truncation h, ← dominates_iff]
  have he (r : ℝ) (K : Cube k → Cube k → ℝ) (f : Cube k → ℝ) :
      (∑ z, SketchLimit.mass r z * ∑ y, K ((SketchLimit.truncation h).map z) y * f y) =
        ∑ x, SketchLimit.mass r x * ∑ y, K x y * f y :=
    SketchLimit.truncation_marginal h r (fun x => ∑ y, K x y * f y)
  simp only [Dominates, he]

/-- Best among all single full-rank binary sketches of these dimensions. -/
def Best (p q : ℝ) (A : Sketch n k) : Prop := ∀ B : Sketch n k, Dominates p q A B

theorem best_iff (p q : ℝ) (A : Sketch n k) :
    Best p q A ↔ SketchExistence.BestFull p q n (columns A) := by
  constructor
  · intro h
    refine ⟨columns_length A, columns_reach A, ?_⟩
    intro l hl hr
    have hd := (dominates_iff p q A _).mp (h (ofColumns l hl hr))
    rwa [columns_ofColumns] at hd
  · intro h B
    exact (dominates_iff p q A B).mpr (h.2.2 _ (columns_length B) (columns_reach B))

theorem exists_best_iff (n k : ℕ) (p q : ℝ) :
    (∃ A : Sketch n k, Best p q A) ↔
      ∃ l : List (Cube k), SketchExistence.BestFull p q n l := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨columns A, (best_iff p q A).mp h⟩
  · rintro ⟨l, h⟩
    refine ⟨ofColumns l h.1 h.2.1, (best_iff p q _).mpr ?_⟩
    rwa [columns_ofColumns]

/-- Transfer of the finite interior theorem to arbitrary single matrices. -/
theorem finite_interior {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) (hne : p ≠ q) (h : k ≤ n) :
    (∃ A : Sketch n k, Best p q A) ↔ Best p q (SketchLimit.truncation h) := by
  rw [exists_best_iff, best_iff, columns_truncation]
  exact SketchExistence.finite_interior_full hp hp' hq hq' hne h

end SketchMatrix

#print axioms SketchMatrix.combine
#print axioms SketchMatrix.combine_apply
#print axioms SketchMatrix.combine_unitCol
#print axioms SketchMatrix.combine_columns
#print axioms SketchMatrix.mem_reach_iff
#print axioms SketchMatrix.reach_eq_univ_iff
#print axioms SketchMatrix.combine_expectation
#print axioms SketchMatrix.columns
#print axioms SketchMatrix.columns_length
#print axioms SketchMatrix.columns_reach
#print axioms SketchMatrix.expectation_columns
#print axioms SketchMatrix.ofColumns
#print axioms SketchMatrix.columns_ofColumns
#print axioms SketchMatrix.columns_injective
#print axioms SketchMatrix.ofColumns_columns
#print axioms SketchMatrix.columnsEquiv
#print axioms SketchMatrix.expectation_ofColumns
#print axioms SketchMatrix.columns_truncation
#print axioms SketchMatrix.entrywise_iff_tests
#print axioms SketchMatrix.Dominates
#print axioms SketchMatrix.dominates_iff
#print axioms SketchMatrix.padded_dominates_iff
#print axioms SketchMatrix.Best
#print axioms SketchMatrix.best_iff
#print axioms SketchMatrix.exists_best_iff
#print axioms SketchMatrix.finite_interior
