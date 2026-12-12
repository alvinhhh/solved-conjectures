import RankBallBound
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*} [Field F] [Fintype J]

section Counting
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Union of the supports of all vectors of coefficients parametrized by V. -/
def checkUnion (L : J → Module.Dual F V) : Finset J :=
  Finset.univ.filter fun i => L i ≠ 0

variable [Fintype F] [Fintype V] [FiniteDimensional F V]

private theorem active_count (φ : Module.Dual F V) (hne : φ ≠ 0) :
    Fintype.card F * (Finset.univ.filter fun v => φ v ≠ 0).card =
      Fintype.card V * (Fintype.card F - 1) := by
  have hker : Fintype.card F * Fintype.card (LinearMap.ker φ) = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ),
      Module.card_eq_pow_finrank (K := F) (V := V),
      ← Module.Dual.finrank_ker_add_one_of_ne_zero hne, pow_succ, Nat.mul_comm]
  have hcard : (Finset.univ.filter fun v => φ v ≠ 0).card =
      Fintype.card V - Fintype.card (LinearMap.ker φ) := by
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl (fun v => φ v = 0)]
    rfl
  rw [hcard, Nat.mul_sub, hker, Nat.mul_sub, Nat.mul_one, Nat.mul_comm]

/-- Count incidences of a nonzero coefficient and its coordinate in two ways. -/
theorem check_union_count (L : J → Module.Dual F V) {H : ℕ}
    (hw : ∀ v : V, v ≠ 0 → (Finset.univ.filter fun i => L i v ≠ 0).card = H) :
    (checkUnion L).card * (Fintype.card V * (Fintype.card F - 1)) =
      Fintype.card F * ((Fintype.card V - 1) * H) := by
  have hrows : (∑ v : V, (Finset.univ.filter fun i => L i v ≠ 0).card) =
      (Fintype.card V - 1) * H := by
    calc
      _ = ∑ v : V with v ≠ 0, (Finset.univ.filter fun i => L i v ≠ 0).card := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v _ hv
        have hv0 : v = 0 := by simpa using hv
        simp [hv0]
      _ = _ := by
        rw [Finset.sum_const_nat (m := H) fun v hv => hw v (Finset.mem_filter.mp hv).2]
        rw [← Fintype.card_subtype, Fintype.card_subtype_compl (fun v : V => v = 0)]
        simp
  rw [← hrows]
  calc
    _ = ∑ i ∈ checkUnion L, Fintype.card F * (Finset.univ.filter fun v => L i v ≠ 0).card := by
      symm
      exact Finset.sum_const_nat fun i hi => active_count (L i) (Finset.mem_filter.mp hi).2
    _ = ∑ i, Fintype.card F * (Finset.univ.filter fun v => L i v ≠ 0).card := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hzero : L i = 0 := by simpa [checkUnion] using hi
      simp [hzero]
    _ = _ := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]

private theorem volume_arithmetic {q n s m H : ℕ} (hm : 0 < m) (hs : s ≤ n)
    (hH : q * H = 1 + n * (q - 1))
    (h : s * (m * (q - 1)) = q * ((m - 1) * H)) :
    m * (1 + (n - s) * (q - 1)) = q * H := by
  have he : m * (s * (q - 1)) + q * H = m * (q * H) := by
    rw [Nat.mul_left_comm m s, h, ← Nat.mul_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
      Nat.mul_left_comm]
  rw [hH] at he ⊢
  rw [show n * (q - 1) = (n - s) * (q - 1) + s * (q - 1) by
    rw [← Nat.add_mul, Nat.sub_add_cancel hs]] at he ⊢
  rw [← Nat.add_assoc 1, Nat.mul_add m (1 + _)] at he
  omega

/-- Removing the union of supports divides the Hamming ball volume by the size
of the check space. -/
theorem check_union_volume (L : J → Module.Dual F V) {H : ℕ}
    (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (hw : ∀ v : V, v ≠ 0 → (Finset.univ.filter fun i => L i v ≠ 0).card = H) :
    Fintype.card F ^ Module.finrank F V *
      (1 + (Fintype.card J - (checkUnion L).card) * (Fintype.card F - 1)) =
      Fintype.card F * H := by
  rw [← Module.card_eq_pow_finrank (V := V)]
  exact volume_arithmetic Fintype.card_pos (Finset.card_le_univ _) hH (check_union_count L hw)

end Counting

section Extraction
variable {C : Set (J → F)}

/-- Coordinate coefficients in the original order of the code. -/
def checkCoordinate (σ : Equiv.Perm J) (W : Submodule F (Module.Dual F (J → F))) (i : J) :
    Module.Dual F W :=
  ((Module.Dual.eval F (J → F)) (Pi.single (σ i) 1)).comp W.subtype

private lemma perm_single_sum (σ : Equiv.Perm J) (w : J → F) :
    (∑ j, Pi.single (σ j) (w (σ j))) = w := by
  funext k
  rw [Finset.sum_apply, Fintype.sum_eq_single (σ.symm k)]
  · simp
  · intro j hj
    exact Pi.single_eq_of_ne (show k ≠ σ j by rintro rfl; simp at hj) _

private lemma relabel_difference (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (w : J → F) :
    relabel σ π w - relabel σ π 0 =
      ∑ j, Pi.single (σ j) (π j (w j) - π j 0) := by
  funext k
  rw [Finset.sum_apply, Fintype.sum_eq_single (σ.symm k)]
  · simp [relabel]
  · intro j hj
    exact Pi.single_eq_of_ne (show k ≠ σ j by rintro rfl; simp at hj) _

private def normalizedPerm (p : Equiv.Perm F) (a : F) (ha : a ≠ 0) :
    Equiv.Perm F where
  toFun x := a * (p x - p 0)
  invFun y := p.symm (a⁻¹ * y + p 0)
  left_inv x := by simp [ha]
  right_inv y := by simp [ha]

/-- Extract a check with the exact support of a prescribed functional. -/
private theorem extract_functional (h0 : 0 ∈ C) (σ : Equiv.Perm J)
    (π : J → Equiv.Perm F) (φ : Module.Dual F (J → F)) (hφ : φ ≠ 0)
    (hmem : φ ∈ (affineSpan F (relabel σ π '' C)).direction.dualAnnihilator) :
    let s := Finset.univ.filter fun i => φ (Pi.single (σ i) 1) ≠ 0
    s.Nonempty ∧ ∃ f : J → Equiv.Perm F, (∀ i, f i 0 = 0) ∧ ∀ c ∈ C, check s f c = 0 := by
  have hker := (Submodule.mem_dualAnnihilator φ).mp hmem
  let L := affineSpan F (relabel σ π '' C)
  have hL (c : J → F) (hc : c ∈ C) : relabel σ π c ∈ L :=
    subset_affineSpan F _ ⟨c, hc, rfl⟩
  have hbase := hL 0 h0
  let a : J → F := fun i => φ (Pi.single (σ i) 1)
  have hsingle (i : J) (x : F) : φ (Pi.single (σ i) x) = a i * x := by
    have he : Pi.single (σ i) x = x • Pi.single (σ i) (1 : F) := by
      simp [← Pi.single_smul]
    rw [he, map_smul]
    exact mul_comm x (a i)
  have hnonzero : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply hφ
    apply LinearMap.ext
    intro w
    change φ w = 0
    rw [← perm_single_sum σ w, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hsingle, h j, zero_mul]
  let s : Finset J := Finset.univ.filter fun i => a i ≠ 0
  let f : J → Equiv.Perm F := fun i =>
    if hi : a i ≠ 0 then normalizedPerm (π i) (a i) hi else Equiv.refl F
  refine ⟨?_, f, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro i
    dsimp only [f]
    by_cases hi : a i ≠ 0
    · rw [dite_eq_left hi]
      change a i * (π i 0 - π i 0) = 0
      simp
    · rw [dite_eq_right hi]
      rfl
  · intro c hc
    have hvan : φ (relabel σ π c - relabel σ π 0) = 0 :=
      hker _ (AffineSubspace.vsub_mem_direction (hL c hc) hbase)
    rw [relabel_difference, map_sum] at hvan
    simp_rw [hsingle] at hvan
    change ∑ i ∈ s, f i (c i) = 0
    calc
      ∑ i ∈ s, f i (c i) = ∑ i ∈ s, a i * (π i (c i) - π i 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp [f, hai, normalizedPerm]
      _ = ∑ i, a i * (π i (c i) - π i 0) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hai : a i = 0 := by simpa [s] using hi
        simp [hai]
      _ = 0 := hvan

variable [Fintype F]

theorem check_space_support (hp : Perfect C) (hc : Conic C)
    (hr : affineSpan F C = ⊤) {H : ℕ} (h3 : 3 ≤ H)
    (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (W : Submodule F (Module.Dual F (J → F)))
    (hW : W ≤ (affineSpan F (relabel σ π '' C)).direction.dualAnnihilator)
    (v : W) (hv : v ≠ 0) :
    let s := Finset.univ.filter fun i => checkCoordinate σ W i v ≠ 0
    s.card = H ∧ s ⊆ fixedPositions C := by
  obtain ⟨c, ⟨hc', _⟩, _⟩ := hp 0
  have h0 : 0 ∈ C := by simpa using hc c hc' 0
  have hφ : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨hne, f, hf, hcheck⟩ := extract_functional h0 σ π v.val hφ (hW v.property)
  have he := Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((support_count hp hne hcheck).trans hH.symm)
  refine ⟨he, ?_⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h hh =>
    avoids_shifts hp hc hr (he.symm ▸ h3) hf hcheck i hi h ((shift_iff hc h).mpr hh)⟩

end Extraction

section Bounds
variable [Fintype F] {C : Set (J → F)}

private theorem residual_size {q n s r d : ℕ} (hq : 1 < q) (hs : s ≤ n)
    (hH : q * q ^ d = 1 + n * (q - 1))
    (hv : q ^ r * (1 + (n - s) * (q - 1)) = q * q ^ d) :
    r ≤ d + 1 ∧
      1 + (n - s) * (q - 1) = q ^ (d + 1 - r) ∧
      n - s = (q ^ (d + 1 - r) - 1) / (q - 1) ∧
      s = (q ^ (d + 1) - q ^ (d + 1 - r)) / (q - 1) := by
  rw [← pow_succ'] at hv hH
  have hr : r ≤ d + 1 := by
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [← hv, Nat.mul_add, Nat.mul_one]
    exact Nat.le_add_right _ _
  have hres : 1 + (n - s) * (q - 1) = q ^ (d + 1 - r) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q ^ r from Nat.pow_pos (by omega))
    rw [hv, ← pow_add, Nat.add_sub_of_le hr]
  have ht : 0 < q - 1 := by omega
  refine ⟨hr, hres, ?_, ?_⟩
  · rw [← hres, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ ht]
  · rw [hH, ← hres, Nat.add_sub_add_left, ← Nat.sub_mul, Nat.sub_sub_self hs,
      Nat.mul_div_cancel _ ht]

/-- The union has precisely the prescribed size and all its coordinates
are fixed under every translation symmetry of C. -/
theorem check_space_union (hp : Perfect C) (hc : Conic C)
    (hr : affineSpan F C = ⊤) (d : ℕ) (h3 : 3 ≤ Fintype.card F ^ d)
    (hH : Fintype.card F * Fintype.card F ^ d =
      1 + Fintype.card J * (Fintype.card F - 1))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (W : Submodule F (Module.Dual F (J → F)))
    (hW : W ≤ (affineSpan F (relabel σ π '' C)).direction.dualAnnihilator) :
    let s := checkUnion (F := F) (V := W) (checkCoordinate σ W)
    let r := Module.finrank F W
    let q := Fintype.card F
    s ⊆ fixedPositions C ∧ r ≤ d + 1 ∧
      1 + (Fintype.card J - s.card) * (q - 1) = q ^ (d + 1 - r) ∧
      Fintype.card J - s.card = (q ^ (d + 1 - r) - 1) / (q - 1) ∧
      s.card = (q ^ (d + 1) - q ^ (d + 1 - r)) / (q - 1) := by
  let _ : Fintype W := Fintype.ofInjective (fun v : W => (v.val : (J → F) → F))
    (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))
  have hact := check_space_support hp hc hr h3 hH σ π W hW
  have hv := check_union_volume (F := F) (V := W) (checkCoordinate σ W) hH (fun v hv => (hact v hv).1)
  refine ⟨?_, residual_size Fintype.one_lt_card (Finset.card_le_univ _) hH hv⟩
  intro i hi
  have hne : checkCoordinate σ W i ≠ 0 := (Finset.mem_filter.mp hi).2
  obtain ⟨v, hv⟩ : ∃ v : W, checkCoordinate σ W i v ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  have hv0 : v ≠ 0 := by
    intro he
    exact hv (he ▸ map_zero _)
  exact (hact v hv0).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

/-- Independent affine checks after relabeling force a small translation kernel. -/
theorem check_space_dimension_bound (hp : Perfect C) (hc : Conic C)
    (hr : affineSpan F C = ⊤) (d : ℕ) (h3 : 3 ≤ Fintype.card F ^ d)
    (hH : Fintype.card F * Fintype.card F ^ d =
      1 + Fintype.card J * (Fintype.card F - 1))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (W : Submodule F (Module.Dual F (J → F)))
    (hW : W ≤ (affineSpan F (relabel σ π '' C)).direction.dualAnnihilator) :
    let r := Module.finrank F W
    r ≤ d + 1 ∧ Module.finrank F (translationKernel C) + (d + 1 - r) ≤
      (Fintype.card F ^ (d + 1 - r) - 1) / (Fintype.card F - 1) := by
  obtain ⟨hs, hrd, hvol, hlength, _⟩ := check_space_union hp hc hr d h3 hH σ π W hW
  obtain ⟨c, ⟨hc', _⟩, _⟩ := hp 0
  have h0 : 0 ∈ C := by simpa using hc c hc' 0
  have hb := kernel_punctured_ball_bound hp h0 (checkUnion (F := F) (V := W) (checkCoordinate σ W))
    (fun h i hi => kernel_zero_on_fixedPositions i (hs hi) h)
  rw [hvol, ← Nat.pow_add, hlength] at hb
  exact ⟨hrd, (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hb⟩

/-- Take all affine checks, giving a bound in terms of the actual rank defect. -/
theorem rank_defect_bound (hp : Perfect C) (hc : Conic C)
    (hr : affineSpan F C = ⊤) (d : ℕ) (h3 : 3 ≤ Fintype.card F ^ d)
    (hH : Fintype.card F * Fintype.card F ^ d =
      1 + Fintype.card J * (Fintype.card F - 1))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    let r := Fintype.card J - Module.finrank F (affineSpan F (relabel σ π '' C)).direction
    r ≤ d + 1 ∧ Module.finrank F (translationKernel C) + (d + 1 - r) ≤
      (Fintype.card F ^ (d + 1 - r) - 1) / (Fintype.card F - 1) := by
  let A := (affineSpan F (relabel σ π '' C)).direction
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  rw [Module.finrank_pi] at he
  have hdim : Module.finrank F A.dualAnnihilator = Fintype.card J - Module.finrank F A := by
    omega
  have hb := check_space_dimension_bound hp hc hr d h3 hH σ π A.dualAnnihilator le_rfl
  rw [hdim] at hb
  exact hb

end Bounds
end RankKernel
