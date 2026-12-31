import SharpFamilies

/-! A projection which keeps all the steps only discards complements.
Equality is detected by the common period group. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G]
variable {H K : AddSubgroup G} {A : Set G}

theorem common_congr (h : codes H A = codes K A) : common H A = common K A := by
  ext x
  change (∀ B, B ∈ codes H A → x ∈ per B) ↔ (∀ B, B ∈ codes K A → x ∈ per B)
  rw [h]

theorem top_cover (hA : A.Nonempty) : Cover ⊤ A Set.univ := by
  obtain ⟨a,ha⟩ := hA
  exact ⟨Set.mem_univ _,le_per_iff.mpr (fun _ _ _ _ => Set.mem_univ _),
    fun _ => ⟨a,ha,Set.mem_univ _⟩,fun _ _ _ _ _ _ _ => AddSubgroup.mem_top _⟩

theorem count_top (hA : A.Nonempty) : count ⊤ A = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Set.univ,top_cover hA⟩,?_⟩
  rintro ⟨B,hB⟩
  change Cover ⊤ A B at hB
  apply Subtype.ext
  change B = Set.univ
  exact Set.eq_univ_of_forall fun _ => move_mem hB.stable hB.zero (AddSubgroup.mem_top _)

theorem common_top_of_empty (h : ¬(codes H A).Nonempty) : common H A = ⊤ := by
  apply top_unique
  intro _ _ B hB
  exact (h ⟨B,hB⟩).elim

theorem thin_of_common_lt (h : common H A < ⊤) : Thin H (common H A) A := by
  apply common_thin
  by_contra he
  exact h.ne (common_top_of_empty he)

variable [Finite G]

theorem count_pos_iff : 0 < count H A ↔ (codes H A).Nonempty := by
  rw [count,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨B⟩,_⟩
    exact ⟨B.val,B.property⟩
  · rintro ⟨B,hB⟩
    exact ⟨⟨⟨B,hB⟩⟩,inferInstance⟩

theorem count_ge (hk : H ≤ K) (inj : Thin H K A) : count K A ≤ count H A := by
  let f : codes K A → codes H A := fun B => ⟨B.val,codes_le hk inj B.property⟩
  exact Nat.card_le_card_of_injective f fun _ _ e =>
    Subtype.ext (congrArg (fun x : codes H A => x.val) e)

theorem count_eq (hk : H ≤ K) (inj : Thin H K A) :
    count H A = count K A ↔ K ≤ common H A := by
  rw [← codes_eq hk inj]
  constructor
  · intro eq
    let f : codes K A → codes H A := fun B => ⟨B.val,codes_le hk inj B.property⟩
    have hi : Function.Injective f := fun _ _ e =>
      Subtype.ext (congrArg (fun x : codes H A => x.val) e)
    have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,eq.symm⟩).surjective
    apply Set.Subset.antisymm _ (codes_le hk inj)
    intro B hB
    obtain ⟨C,hC⟩ := hs ⟨B,hB⟩
    have h : C.val = B := congrArg Subtype.val hC
    exact h ▸ C.property
  · intro eq
    rw [count,count,eq]


end SharpSeries
