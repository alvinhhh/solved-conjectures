import FoldDurfee
import FoldCells
import FoldSeparate

namespace FoldGap

def ValidP (μ : YoungDiagram) (d : ℕ) : Prop :=
  monotoneFold d (arms μ d) (legs μ d)

def ValidC (μ : YoungDiagram) (d : ℕ) : Prop :=
  decreasing (gaps d (arms μ d)) ∧ decreasing (gaps d (legs μ d))

private def profileWordEquiv (d : ℕ) : {a : ℕ → ℕ // profile d a} ≃ Word d where
  toFun a := gaps d a.val
  invFun g := ⟨strip g, strip_profile g⟩
  left_inv a := Subtype.ext (strip_gaps a.property)
  right_inv := gaps_strip

private noncomputable def diagramWords (d : ℕ) :
    {μ : YoungDiagram // IsDurfee μ d} ≃ Word d × Word d :=
  (diagramEquiv d).trans ((profileWordEquiv d).prodCongr (profileWordEquiv d))

/-- Restrict the diagram correspondence by both cell count and a condition on the gaps. -/
private noncomputable def fixedWords (d n : ℕ) (valid : YoungDiagram → ℕ → Prop)
    (ok : Word d × Word d → Prop)
    (hv : ∀ μ : {μ : YoungDiagram // IsDurfee μ d}, valid μ.val d ↔ ok (diagramWords d μ)) :
    {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ valid μ d} ≃
      {w : {p : Word d × Word d // ok p} // cells w.val.1 w.val.2 = n} := by
  let e := diagramWords d
  have hc (μ : {μ : YoungDiagram // IsDurfee μ d}) :
      cells (e μ).1 (e μ).2 = μ.val.card := by
    change cells (gaps d (arms μ.val d)) (gaps d (legs μ.val d)) = _
    rw [cells, strip_gaps (arms_profile μ.property), strip_gaps (legs_profile μ.property)]
    exact (card_zone (mem_zone μ.property)).symm
  refine {
    toFun := fun μ =>
      let x := (⟨μ.val, μ.property.1⟩ : {μ : YoungDiagram // IsDurfee μ d})
      ⟨⟨e x, (hv x).mp μ.property.2.2⟩, (hc x).trans μ.property.2.1⟩
    invFun := fun w => ⟨(e.symm w.val.val).val, (e.symm w.val.val).property, ?_, ?_⟩
    left_inv := fun μ => Subtype.ext (congrArg (fun s : {x : YoungDiagram // IsDurfee x d} => s.val)
      (e.symm_apply_apply ⟨μ.val, μ.property.1⟩))
    right_inv := fun w => Subtype.ext (Subtype.ext (e.apply_symm_apply w.val.val))
  }
  · rw [← hc, e.apply_symm_apply]
    exact w.property
  · apply (hv (e.symm w.val.val)).mpr
    change ok (e (e.symm w.val.val))
    rw [e.apply_symm_apply]
    exact w.val.property

noncomputable def diagramParamEquiv (d n : ℕ) :
    {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ ValidP μ d} ≃
      {p : Parameters d // parameterSize p = n} := by
  let e : Parameters d ≃ Foldable d := ⟨build, extract, extract_build, build_extract⟩
  refine (fixedWords d n ValidP (fun p => plane p.1 p.2)
    (fun μ => (profile_plane (arms_profile μ.property) (legs_profile μ.property)).symm)).trans
      (Equiv.subtypeEquiv e ?_).symm
  intro p
  exact ⟨fun h => (build_size p).trans h, fun h => (build_size p).symm.trans h⟩

private def separateWords (d : ℕ) :
    SeparateData d × SeparateData d ≃
      {p : Word d × Word d // decreasing p.1 ∧ decreasing p.2} where
  toFun p := ⟨(separateBuild p.1, separateBuild p.2), separate_valid p.1, separate_valid p.2⟩
  invFun w := (separateSplit w.val.1 w.property.1, separateSplit w.val.2 w.property.2)
  left_inv p := Prod.ext (separate_unique (separate_restore _ (separate_valid p.1)))
    (separate_unique (separate_restore _ (separate_valid p.2)))
  right_inv w := Subtype.ext (Prod.ext (separate_restore _ w.property.1)
    (separate_restore _ w.property.2))

noncomputable def diagramSeparateEquiv (d n : ℕ) :
    {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ ValidC μ d} ≃
      {p : SeparateData d × SeparateData d // separateSize p.1 p.2 = n} := by
  refine (fixedWords d n ValidC (fun p => decreasing p.1 ∧ decreasing p.2)
    (fun _ => Iff.rfl)).trans (Equiv.subtypeEquiv (separateWords d) ?_).symm
  intro p
  have hs := separate_cells p.1 p.2
  exact ⟨fun h => hs.trans h, fun h => hs.symm.trans h⟩

end FoldGap
