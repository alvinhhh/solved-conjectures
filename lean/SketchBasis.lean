import SketchLimit

noncomputable section

namespace SketchLimit

variable {k n : ℕ}

/-- Fill the coordinates outside the selected set with zeros. -/
private def pad (s : Finset (Fin n)) : (s → Bit) →ₗ[Bit] Cube n where
  toFun x i := if hi : i ∈ s then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]

private theorem pad_inside (s : Finset (Fin n)) (x : s → Bit) (i : s) :
    pad s x i = x i := by simp [pad, i.property]

private theorem pad_outside (s : Finset (Fin n)) (x : s → Bit) {i : Fin n}
    (hi : i ∉ s) : pad s x i = 0 := by simp [pad, hi]

/-- A minimal set of columns spanning the target has trivial kernel. -/
private theorem select_columns (A : Sketch n k) :
    ∃ s : Finset (Fin n), Function.Bijective (A.map.comp (pad s)) := by
  classical
  let P := fun s : Finset (Fin n) =>
    ∀ y : Cube k, ∃ z : Cube n, (∀ i, i ∉ s → z i = 0) ∧ A.map z = y
  have hP : P Finset.univ := by
    intro y
    obtain ⟨z, hz⟩ := A.onto y
    exact ⟨z, by simp, hz⟩
  obtain ⟨s, hs, hmin⟩ := (Finset.univ.filter P).exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
  have span : P s := (Finset.mem_filter.mp hs).2
  refine ⟨s, ?_, ?_⟩
  · intro x x' heq
    let d := pad s x - pad s x'
    have hd : A.map d = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr heq)
    funext i
    by_contra hne
    have hi : d i ≠ 0 := by
      simpa only [d, Pi.sub_apply, pad_inside, ne_eq, sub_eq_zero] using hne
    have one : d i = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hi
    have smaller : P (s.erase i.val) := by
      intro y
      obtain ⟨z, hz, hy⟩ := span y
      refine ⟨z - z i • d, ?_, by simp [map_sub, map_smul, hd, hy]⟩
      intro j hj
      by_cases hji : j = i.val
      · subst j
        simp [smul_eq_mul, one]
      · have hj' : j ∉ s := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
        simp [hz j hj', d, pad_outside s _ hj']
    exact (Finset.card_erase_lt_of_mem i.property).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, smaller⟩))
  · intro y
    obtain ⟨z, hz, hy⟩ := span y
    refine ⟨fun i => z i, ?_⟩
    have hpad : pad s (fun i => z i) = z := by
      funext i
      by_cases hi : i ∈ s
      · exact pad_inside s _ ⟨i, hi⟩
      · exact (pad_outside s _ hi).trans (hz i hi).symm
    rw [LinearMap.comp_apply, hpad, hy]

private def outside (s : Finset (Fin n)) (z : Cube n) : Cube n :=
  fun i => if i ∈ s then 0 else z i

/-- Exchange the selected bits with a second independent word. -/
private theorem resample (s : Finset (Fin n)) (b : s ≃ Fin k) (p : ℝ) (g : Cube n → ℝ) :
    (∑ z, mass p z * g z) =
      ∑ z, mass p z * ∑ u : Cube k, mass p u * g (pad s (u ∘ b) + outside s z) := by
  let get : Cube n → Cube k := fun z i => z (b.symm i)
  let put : Cube n → Cube k → Cube n := fun z u => pad s (u ∘ b) + outside s z
  have inside (z : Cube n) (u : Cube k) (i : s) : put z u i = u (b i) := by
    simp [put, pad_inside, outside, i.property]
  have away (z : Cube n) (u : Cube k) {i : Fin n} (hi : i ∉ s) : put z u i = z i := by
    simp [put, pad_outside s _ hi, outside, hi]
  have readback (z : Cube n) (u : Cube k) : get (put z u) = u := by
    funext i
    simp [get, inside]
  let swap : Cube n × Cube k → Cube n × Cube k := fun t => (put t.1 t.2, get t.1)
  have hinv : Function.Involutive swap := by
    rintro ⟨z, u⟩
    change (put (put z u) (get z), get (put z u)) = (z, u)
    rw [readback]
    congr 1
    funext i
    by_cases hi : i ∈ s
    · simpa [get] using inside (put z u) (get z) ⟨i, hi⟩
    · rw [away _ _ hi, away _ _ hi]
  have splitMass (z : Cube n) :
      mass p z = mass p (get z) * ∏ i ∈ sᶜ, bitMass p (z i) := by
    unfold mass
    rw [← Finset.prod_mul_prod_compl s (fun i => bitMass p (z i))]
    apply congrArg (fun a : ℝ => a * ∏ i ∈ sᶜ, bitMass p (z i))
    symm
    refine Finset.prod_bij (fun i _ => (b.symm i).val)
      (fun i _ => (b.symm i).property) ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ hij
      exact b.symm.injective (Subtype.ext hij)
    · intro i hi
      exact ⟨b ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (b.symm_apply_apply ⟨i, hi⟩)⟩
  have preserve (z : Cube n) (u : Cube k) :
      mass p (put z u) * mass p (get z) = mass p z * mass p u := by
    have hc : (∏ i ∈ sᶜ, bitMass p (put z u i)) = ∏ i ∈ sᶜ, bitMass p (z i) := by
      exact Finset.prod_congr rfl fun i hi => by rw [away _ _ (Finset.mem_compl.mp hi)]
    rw [splitMass (put z u), readback, hc, splitMass z]
    ac_rfl
  let F : Cube n × Cube k → ℝ := fun t => mass p t.1 * mass p t.2 * g t.1
  calc
    _ = ∑ t, F t := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← Finset.sum_mul, ← Finset.mul_sum, mass_total, mul_one]
    _ = ∑ t, F (swap t) := (Equiv.sum_comp (Function.Involutive.toPerm swap hinv) F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [F, swap, preserve]
      simp only [put, mul_assoc, Finset.mul_sum]

theorem coordinate_basis (A : Sketch n k) :
    ∃ (e : Cube k ≃ₗ[Bit] Cube k) (w : Cube n → Cube k),
      ∀ (p : ℝ) (f : Cube k → ℝ),
        (∑ z, mass p z * f (A.map z)) =
          ∑ z, mass p z * ∑ u, mass p u * f (e u + w z) := by
  obtain ⟨s, hs⟩ := select_columns A
  let cols := LinearEquiv.ofBijective (A.map.comp (pad s)) hs
  have hcard : Fintype.card s = Fintype.card (Fin k) := by
    have h := Fintype.card_congr cols.toEquiv
    change Fintype.card (s → Bit) = Fintype.card (Fin k → Bit) at h
    rw [Fintype.card_fun, Fintype.card_fun] at h
    exact Nat.pow_right_injective (le_of_eq (ZMod.card 2).symm) h
  let b : s ≃ Fin k := Fintype.equivOfCardEq hcard
  let reindex : Cube k ≃ₗ[Bit] (s → Bit) :=
    { toFun := fun u => u ∘ b
      invFun := fun x => x ∘ b.symm
      left_inv := by intro u; funext i; simp
      right_inv := by intro x; funext i; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨reindex.trans cols, fun z => A.map (outside s z), ?_⟩
  intro p f
  have h := resample s b p (fun z => f (A.map z))
  simp only [map_add] at h
  exact h

#print axioms coordinate_basis

end SketchLimit
