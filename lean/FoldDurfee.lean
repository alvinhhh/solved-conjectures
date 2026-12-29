import FoldDiagram

/-! Durfee decomposition of finite Young diagrams into two padded profiles. -/
namespace FoldGap

open YoungDiagram

theorem existsUnique_durfee (μ : YoungDiagram) : ∃! d, IsDurfee μ d := by
  have hex : ∃ k : ℕ, (k, k) ∉ μ := by
    refine ⟨μ.rowLen 0, fun h => ?_⟩
    exact lt_irrefl _ (mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl h))
  refine ⟨Nat.find hex, ⟨fun _ hi => not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩, ?_⟩
  intro e he
  exact le_antisymm (le_of_not_gt fun h => Nat.find_spec hex (he.1 _ h))
    (Nat.find_min' hex he.2)

private theorem truncated_profile (f : ℕ → ℕ) (hf : Antitone f) (d : ℕ) :
    profile d (fun i => if i < d then f i - d else 0) := by
  constructor
  · intro i hi
    simp only [ite_eq_left hi]
    split
    · exact Nat.sub_le_sub_right (hf (Nat.le_succ i)) _
    · exact Nat.zero_le _
  · intro i hi
    exact ite_eq_right (not_lt.mpr hi)

theorem arms_profile {μ : YoungDiagram} {d : ℕ} (h : IsDurfee μ d) :
    profile d (arms μ d) := by
  obtain ⟨_, _⟩ := h
  exact truncated_profile μ.rowLen (fun {_ _} hij => μ.rowLen_anti _ _ hij) d

theorem legs_profile {μ : YoungDiagram} {d : ℕ} (h : IsDurfee μ d) :
    profile d (legs μ d) := by
  obtain ⟨_, _⟩ := h
  exact truncated_profile μ.colLen (fun {_ _} hij => μ.colLen_anti _ _ hij) d

theorem mem_zone {μ : YoungDiagram} {d : ℕ} (h : IsDurfee μ d) (i j : ℕ) :
    (i,j) ∈ μ ↔ zone d (arms μ d) (legs μ d) i j := by
  constructor
  · intro hij
    by_cases hi : i < d
    · have := mem_iff_lt_rowLen.mp hij
      exact Or.inl ⟨hi, by rw [arms, ite_eq_left hi]; omega⟩
    · have hj : j < d := lt_of_not_ge fun hj =>
        h.2 (μ.up_left_mem (le_of_not_gt hi) hj hij)
      have := mem_iff_lt_colLen.mp hij
      exact Or.inr ⟨hj, by rw [legs, ite_eq_left hj]; omega⟩
  · have square (hi : i < d) (hj : j < d) : (i,j) ∈ μ :=
      μ.up_left_mem (le_max_left i j) (le_max_right i j) (h.1 _ (max_lt hi hj))
    rintro (⟨hi, hj⟩ | ⟨hj, hi⟩)
    · by_cases hj' : j < d
      · exact square hi hj'
      rw [arms, ite_eq_left hi] at hj
      exact mem_iff_lt_rowLen.mpr (by omega)
    · by_cases hi' : i < d
      · exact square hi' hj
      rw [legs, ite_eq_left hj] at hi
      exact mem_iff_lt_colLen.mpr (by omega)

private theorem profile_anti {d : ℕ} {a : ℕ → ℕ} (ha : profile d a) : Antitone a := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i < d
  · exact ha.1 i hi
  · rw [ha.2 (i+1) (by omega)]
    exact Nat.zero_le _

section Reconstruction

variable {d : ℕ} {a b : ℕ → ℕ}

open scoped Classical in
private noncomputable def zoneCells (d : ℕ) (a b : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + b 0) ×ˢ Finset.range (d + a 0)).filter fun p => zone d a b p.1 p.2

private theorem mem_zoneCells (ha : profile d a) (hb : profile d b) (i j : ℕ) :
    (i,j) ∈ zoneCells d a b ↔ zone d a b i j := by
  classical
  simp only [zoneCells, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine and_iff_right_of_imp ?_
  intro hz
  have hai := profile_anti ha (Nat.zero_le i)
  have hbj := profile_anti hb (Nat.zero_le j)
  unfold zone at hz
  omega

private noncomputable def ofProfiles (ha : profile d a) (hb : profile d b) : YoungDiagram where
  cells := zoneCells d a b
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨hi : k ≤ i, hj : l ≤ j⟩ h
    rw [Finset.mem_coe, mem_zoneCells ha hb] at h ⊢
    rcases h with ⟨hid, hja⟩ | ⟨hjd, hib⟩
    · exact Or.inl ⟨hi.trans_lt hid,
        (hj.trans_lt hja).trans_le (Nat.add_le_add_left (profile_anti ha hi) d)⟩
    · exact Or.inr ⟨hj.trans_lt hjd,
        (hi.trans_lt hib).trans_le (Nat.add_le_add_left (profile_anti hb hj) d)⟩

private theorem mem_ofProfiles (ha : profile d a) (hb : profile d b) (i j : ℕ) :
    (i,j) ∈ ofProfiles ha hb ↔ zone d a b i j :=
  mem_zoneCells ha hb i j

private theorem durfee_ofProfiles (ha : profile d a) (hb : profile d b) :
    IsDurfee (ofProfiles ha hb) d := by
  constructor
  · intro i hi
    exact (mem_ofProfiles ha hb i i).mpr (Or.inl ⟨hi, by omega⟩)
  · rw [mem_ofProfiles, zone]
    omega

private theorem arms_ofProfiles (ha : profile d a) (hb : profile d b) :
    arms (ofProfiles ha hb) d = a := by
  funext i
  unfold arms
  split
  · have hr : (ofProfiles ha hb).rowLen i = d + a i := by
      apply eq_of_forall_lt_iff
      intro j
      rw [← mem_iff_lt_rowLen, mem_ofProfiles, zone]
      omega
    rw [hr, Nat.add_sub_cancel_left]
  · exact (ha.2 i (by omega)).symm

private theorem legs_ofProfiles (ha : profile d a) (hb : profile d b) :
    legs (ofProfiles ha hb) d = b := by
  funext j
  unfold legs
  split
  · have hc : (ofProfiles ha hb).colLen j = d + b j := by
      apply eq_of_forall_lt_iff
      intro i
      rw [← mem_iff_lt_colLen, mem_ofProfiles, zone]
      omega
    rw [hc, Nat.add_sub_cancel_left]
  · exact (hb.2 j (by omega)).symm

end Reconstruction

/-- At fixed Durfee size, the right and lower profiles determine the diagram. -/
noncomputable def diagramEquiv (d : ℕ) :
    {μ : YoungDiagram // IsDurfee μ d} ≃
      ({a : ℕ → ℕ // profile d a} × {b : ℕ → ℕ // profile d b}) where
  toFun μ := (⟨arms μ.val d, arms_profile μ.property⟩, ⟨legs μ.val d, legs_profile μ.property⟩)
  invFun p := ⟨ofProfiles p.1.property p.2.property, durfee_ofProfiles p.1.property p.2.property⟩
  left_inv μ := by
    apply Subtype.ext
    apply SetLike.ext
    rintro ⟨i,j⟩
    exact (mem_ofProfiles (arms_profile μ.property) (legs_profile μ.property) i j).trans
      (mem_zone μ.property i j).symm
  right_inv p := Prod.ext (Subtype.ext (arms_ofProfiles p.1.property p.2.property))
    (Subtype.ext (legs_ofProfiles p.1.property p.2.property))

@[simp] theorem diagramEquiv_fst (d : ℕ) (μ : {μ : YoungDiagram // IsDurfee μ d}) :
    ((diagramEquiv d μ).1).val = arms μ.val d := rfl

@[simp] theorem diagramEquiv_snd (d : ℕ) (μ : {μ : YoungDiagram // IsDurfee μ d}) :
    ((diagramEquiv d μ).2).val = legs μ.val d := rfl

end FoldGap
