import SketchLimit

noncomputable section

namespace SketchLimit

variable {k : ℕ} {p q : ℝ}

private lemma switch_ratio (hs : rho p * rho q ≤ 0) :
    0 ≤ rho p / (q - p) := by
  unfold rho at *
  rcases mul_nonpos_iff.mp hs with h | h
  · exact div_nonneg h.1 (by linarith [h.1, h.2])
  · exact div_nonneg_of_nonpos h.1 (by linarith [h.1, h.2])

-- Preserve the first marginal and complement the second.
private lemma switch_one (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hs : rho p * rho q ≤ 0) (hne : p ≠ q) :
    ∃ K : Bit → Bit → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      (∀ y, ∑ x, bitMass p x * K x y = bitMass p y) ∧
      (∀ y, ∑ x, bitMass q x * K x y = bitMass q (y - 1)) := by
  let a := rho p / (q - p)
  let b := rho q / (p - q)
  have ha : 0 ≤ a := switch_ratio hs
  have hb : 0 ≤ b := switch_ratio (by rwa [mul_comm])
  have hqp := sub_ne_zero.mpr hne.symm
  have hpq := sub_ne_zero.mpr hne
  let K : Bit → Bit → ℝ := fun x y =>
    if x = 0 then (if y = 0 then q * a else p * b)
    else (if y = 0 then (1 - p) * b else (1 - q) * a)
  have bits : ∀ y : Bit, y = 0 ∨ y = 1 := by decide
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold K
    split_ifs
    · exact mul_nonneg hq.1 ha
    · exact mul_nonneg hp.1 hb
    · exact mul_nonneg (sub_nonneg.mpr hp.2) hb
    · exact mul_nonneg (sub_nonneg.mpr hq.2) ha
  · intro x
    rcases bits x with rfl | rfl <;> simp [sum_bits, K, a, b, rho] <;> field_simp <;> ring
  · intro y
    rcases bits y with rfl | rfl <;> simp [sum_bits, K, a, b, rho, bitMass] <;>
      field_simp <;> ring
  · intro y
    rcases bits y with rfl | rfl <;> simp [sum_bits, K, a, b, rho, bitMass] <;>
      field_simp <;> ring

private lemma switch_bit (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hs : rho p * rho q ≤ 0) (hne : p ≠ q) (u v : Bit) :
    ∃ K : Bit → Bit → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      (∀ y, ∑ x, bitMass p x * K x y = bitMass p (y - u)) ∧
      (∀ y, ∑ x, bitMass q x * K x y = bitMass q (y - v)) := by
  have masks : ∀ i j : Bit, i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  rcases masks u v with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun x y => if x = y - u then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro x y
      by_cases h : x = y - u <;> simp [h]
    · intro x
      simp [eq_sub_iff_add_eq]
    · intro y
      simp
    · intro y
      simp
  · simpa only [sub_zero] using switch_one hp hq hs hne
  · obtain ⟨K, hK, hrow, hq', hp'⟩ := switch_one hq hp (by rwa [mul_comm]) hne.symm
    exact ⟨K, hK, hrow, hp', by simpa only [sub_zero] using hq'⟩

private lemma sum_bit_product (g : Fin k → Bit → ℝ) :
    (∑ x : Cube k, ∏ i, g i (x i)) = ∏ i, ∑ b, g i b :=
  (Fintype.prod_sum (κ := fun _ : Fin k => Bit) g).symm

private lemma switch_product (K : Fin k → Bit → Bit → ℝ) (r : ℝ) (u : Cube k)
    (h : ∀ i y, ∑ x, bitMass r x * K i x y = bitMass r (y - u i))
    (f : Cube k → ℝ) :
    (∑ z, mass r z * ∑ y, (∏ i, K i (z i) (y i)) * f y) =
      ∑ z, mass r z * f (z + u) := by
  have law (y : Cube k) :
      (∑ z : Cube k, mass r z * ∏ i, K i (z i) (y i)) = mass r (y - u) := by
    simp only [mass, ← Finset.prod_mul_distrib, Pi.sub_apply]
    rw [sum_bit_product (fun i x => bitMass r x * K i x (y i))]
    simp only [h]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, law]
  symm
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro z
  simp

theorem switch_bits (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hs : rho p * rho q ≤ 0) (hne : p ≠ q) (u v : Cube k) :
    ∃ K : Cube k → Cube k → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      ∀ f : Cube k → ℝ,
        (∑ z, mass p z * ∑ y, K z y * f y) = (∑ z, mass p z * f (z + u)) ∧
        (∑ z, mass q z * ∑ y, K z y * f y) = (∑ z, mass q z * f (z + v)) := by
  let K := fun i => (switch_bit hp hq hs hne (u i) (v i)).choose
  have spec (i : Fin k) := (switch_bit hp hq hs hne (u i) (v i)).choose_spec
  refine ⟨fun x y => ∏ i, K i (x i) (y i), ?_, ?_, ?_⟩
  · intro x y
    exact Finset.prod_nonneg fun i _ => (spec i).1 _ _
  · intro x
    rw [sum_bit_product (fun i => K i (x i))]
    exact Finset.prod_eq_one fun i _ => (spec i).2.1 _
  · intro f
    exact ⟨switch_product K p u (fun i => (spec i).2.2.1) f,
      switch_product K q v (fun i => (spec i).2.2.2) f⟩

end SketchLimit

#print axioms SketchLimit.switch_bits
