import PrimaryTri

namespace PrimaryTrans

private def relabelMap {X Y : Type} (lab : Reindex X Y)
    (f : X → X) : Y → Y :=
  fun y => lab.toFun (f (lab.invFun y))

private def relabelBack {X Y : Type} (lab : Reindex X Y)
    (f : Y → Y) : X → X :=
  fun x => lab.invFun (f (lab.toFun x))

private def relabelFamily {X Y : Type} (lab : Reindex X Y)
    (G : Family X) : Family Y :=
  fun f => G (relabelBack lab f)

private theorem relabelBack_map {X Y : Type} (lab : Reindex X Y)
    (f : X → X) : relabelBack lab (relabelMap lab f) = f := by
  funext x
  exact (lab.left (f (lab.invFun (lab.toFun x)))).trans
    (congrArg f (lab.left x))

private theorem relabelMap_back {X Y : Type} (lab : Reindex X Y)
    (f : Y → Y) : relabelMap lab (relabelBack lab f) = f := by
  funext y
  exact (lab.right (f (lab.toFun (lab.invFun y)))).trans
    (congrArg f (lab.right y))

private theorem relabelMap_id {X Y : Type} (lab : Reindex X Y) :
    relabelMap lab id = id := by
  funext y
  exact lab.right y

private theorem relabelBack_id {X Y : Type} (lab : Reindex X Y) :
    relabelBack lab id = id := by
  funext x
  exact lab.left x

private theorem relabelMap_mul {X Y : Type} (lab : Reindex X Y)
    (f g : X → X) :
    relabelMap lab (f ⋆ₚ g) = relabelMap lab f ⋆ₚ relabelMap lab g := by
  funext y
  exact (congrArg (fun x => lab.toFun (g x))
    (lab.left (f (lab.invFun y)))).symm

private theorem relabelBack_mul {X Y : Type} (lab : Reindex X Y)
    (f g : Y → Y) :
    relabelBack lab (f ⋆ₚ g) = relabelBack lab f ⋆ₚ relabelBack lab g := by
  funext x
  exact (congrArg (fun y => lab.invFun (g y))
    (lab.right (f (lab.toFun x)))).symm

private theorem relabelMutualMap {X Y : Type} (lab : Reindex X Y)
    {f g : X → X} (h : Mutual f g) :
    Mutual (relabelMap lab f) (relabelMap lab g) := by
  constructor
  · intro y
    change lab.toFun (g (lab.invFun (lab.toFun (f (lab.invFun y))))) = y
    rw [lab.left, h.1, lab.right]
  · intro y
    change lab.toFun (f (lab.invFun (lab.toFun (g (lab.invFun y))))) = y
    rw [lab.left, h.2, lab.right]

private theorem relabelMutualBack {X Y : Type} (lab : Reindex X Y)
    {f g : Y → Y} (h : Mutual f g) :
    Mutual (relabelBack lab f) (relabelBack lab g) := by
  constructor
  · intro x
    change lab.invFun (g (lab.toFun (lab.invFun (f (lab.toFun x))))) = x
    rw [lab.right, h.1, lab.left]
  · intro x
    change lab.invFun (f (lab.toFun (lab.invFun (g (lab.toFun x))))) = x
    rw [lab.right, h.2, lab.left]

private theorem relabelGroupOn {X Y : Type} (lab : Reindex X Y)
    {G : Family X} (H : GroupOn G) : GroupOn (relabelFamily lab G) := by
  constructor
  · change G (relabelBack lab id)
    rw [relabelBack_id]
    exact H.one
  · intro f g hf hg
    change G (relabelBack lab (f ⋆ₚ g))
    rw [relabelBack_mul]
    exact H.comp hf hg
  · intro f hf
    obtain ⟨g, hg, hfg⟩ := H.inv hf
    refine ⟨relabelMap lab g, ?_, ?_⟩
    · change G (relabelBack lab (relabelMap lab g))
      rw [relabelBack_map]
      exact hg
    · have h := relabelMutualMap lab hfg
      simpa only [relabelMap_back] using h

private theorem relabelWordMap {X Y : Type} (lab : Reindex X Y)
    {G : Family X} {t f : X → X} (w : Word G t f) :
    Word (relabelFamily lab G) (relabelMap lab t) (relabelMap lab f) := by
  induction w with
  | perm hf =>
    apply Word.perm
    simpa only [relabelFamily, relabelBack_map] using hf
  | letter => exact Word.letter
  | @append f g _ _ ihf ihg =>
    rw [relabelMap_mul]
    exact Word.append ihf ihg

private theorem relabelWordBack {X Y : Type} (lab : Reindex X Y)
    {G : Family X} {t f : Y → Y}
    (w : Word (relabelFamily lab G) t f) :
    Word G (relabelBack lab t) (relabelBack lab f) := by
  induction w with
  | perm hf => exact Word.perm hf
  | letter => exact Word.letter
  | @append f g _ _ ihf ihg =>
    rw [relabelBack_mul]
    exact Word.append ihf ihg

private theorem relabelEdgeMap {X Y : Type} (lab : Reindex X Y)
    {G : Family X} {t x y : X → X} (h : Edge G t x y) :
    Edge (relabelFamily lab G) (relabelMap lab t)
      (relabelMap lab x) (relabelMap lab y) := by
  obtain ⟨u, v, wu, wv, huv, hvu⟩ := h
  refine ⟨relabelMap lab u, relabelMap lab v,
    relabelWordMap lab wu, relabelWordMap lab wv, ?_, ?_⟩
  · exact (relabelMap_mul lab u v).symm.trans
      (congrArg (relabelMap lab) huv)
  · exact (relabelMap_mul lab v u).symm.trans
      (congrArg (relabelMap lab) hvu)

private theorem relabelEdgeBack {X Y : Type} (lab : Reindex X Y)
    {G : Family X} {t x y : Y → Y}
    (h : Edge (relabelFamily lab G) t x y) :
    Edge G (relabelBack lab t) (relabelBack lab x) (relabelBack lab y) := by
  obtain ⟨u, v, wu, wv, huv, hvu⟩ := h
  refine ⟨relabelBack lab u, relabelBack lab v,
    relabelWordBack lab wu, relabelWordBack lab wv, ?_, ?_⟩
  · exact (relabelBack_mul lab u v).symm.trans
      (congrArg (relabelBack lab) huv)
  · exact (relabelBack_mul lab v u).symm.trans
      (congrArg (relabelBack lab) hvu)

private theorem relabelGood {X Y : Type} (lab : Reindex X Y)
    {G : Family X} : Good (relabelFamily lab G) ↔ Good G := by
  constructor
  · intro hg t x y z hxy hyz
    have h := relabelEdgeBack lab (G := G)
      (hg _ _ _ _ (relabelEdgeMap lab hxy) (relabelEdgeMap lab hyz))
    simpa only [relabelBack_map] using h
  · intro hg t x y z hxy hyz
    have h := relabelEdgeMap lab
      (hg _ _ _ _ (relabelEdgeBack lab hxy) (relabelEdgeBack lab hyz))
    simpa only [relabelMap_back] using h

private theorem relabelTrivial {X Y : Type} (lab : Reindex X Y)
    {G : Family X} : Trivial (relabelFamily lab G) ↔ Trivial G := by
  constructor
  · intro ht f hf
    have hmem : relabelFamily lab G (relabelMap lab f) := by
      simpa only [relabelFamily, relabelBack_map] using hf
    have he := congrArg (relabelBack lab) (ht _ hmem)
    simpa only [relabelBack_map, relabelBack_id] using he
  · intro ht f hf
    have he := congrArg (relabelMap lab) (ht _ hf)
    simpa only [relabelMap_back, relabelMap_id] using he

private theorem relabelFull {X Y : Type} (lab : Reindex X Y)
    {G : Family X} : Full (relabelFamily lab G) ↔ Full G := by
  constructor
  · intro hfull f g hfg
    have hmem := hfull (relabelMap lab f) (relabelMap lab g)
      (relabelMutualMap lab hfg)
    change G (relabelBack lab (relabelMap lab f)) at hmem
    simpa only [relabelBack_map] using hmem
  · intro hfull f g hfg
    exact hfull _ _ (relabelMutualBack lab hfg)

theorem relabel_three {X : Type} {G : Family X} (H : GroupOn G)
    (lab : Reindex X Tri)
    (small : ∀ {K : Family Tri}, GroupOn K → (Good K ↔ Trivial K ∨ Full K)) :
    Good G ↔ Trivial G ∨ Full G := by
  have hk : GroupOn (relabelFamily lab G) := relabelGroupOn lab H
  constructor
  · intro h
    have hsmall := (small hk).mp ((relabelGood lab (G := G)).mpr h)
    cases hsmall with
    | inl ht => exact Or.inl ((relabelTrivial lab (G := G)).mp ht)
    | inr hf => exact Or.inr ((relabelFull lab (G := G)).mp hf)
  · intro h
    apply (relabelGood lab (G := G)).mp
    apply (small hk).mpr
    cases h with
    | inl ht => exact Or.inl ((relabelTrivial lab (G := G)).mpr ht)
    | inr hf => exact Or.inr ((relabelFull lab (G := G)).mpr hf)

end PrimaryTrans
