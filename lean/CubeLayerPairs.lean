import CubeLayerColors

/-! Derive the local degree hypotheses from the pairs of marks and the
uniqueness of the colored antipodal edge on each codimension-two face. -/

namespace CubeLayer

open Finset

variable {n : ℕ} {C : Type*}

def partner (x : Vertex n) (i : Fin n) (t : Option (Fin n)) : Vertex n :=
  match t with
  | none => antipode x i
  | some k => mate x i k

theorem partner_fixed (x : Vertex n) (i : Fin n) (t : Option (Fin n)) :
    partner x i t i = x i := by
  cases t <;> simp [partner, antipode, mate]

theorem partner_changes (x : Vertex n) {i j : Fin n} {t : Option (Fin n)}
    (hji : j ≠ i) (ht : t ≠ some j) : partner x i t j = !(x j) := by
  cases t with
  | none => simp [partner, antipode, hji]
  | some k =>
    have h : j ≠ k := fun e => ht (congrArg some e.symm)
    simp [partner, mate, hji, h]

theorem partner_involution (x : Vertex n) (i : Fin n) (t : Option (Fin n)) :
    partner (partner x i t) i t = x := by
  funext j
  cases t with
  | none => by_cases h : j = i <;> simp [partner, antipode, h]
  | some k =>
    by_cases h : j = i ∨ j = k <;> simp [partner, mate, h]

/-- On each side of each layer, the marks of each color form the prescribed pair. -/
def Pairs (R : LayerMarks n C) (T : Targets n) : Prop :=
  ∀ (i : Fin n) (b : Bool) (c : C), ∃ u : Vertex n, u i = b ∧
    ∀ y : Vertex n, y i = b → (R i c y ↔ y = u ∨ y = partner u i (T i b))

/-- A color cannot own two different antipodal edges on the same face. -/
def FaceUnique (E : Edges n C) : Prop :=
  ∀ (x y : Vertex n) (i j : Fin n) (c : C), i ≠ j → y i = x i → y j = x j →
    E c x (mate x i j) → E c y (mate y i j) → y = x ∨ y = mate x i j

variable {R : LayerMarks n C} {T : Targets n} {E : Edges n C}
    {i j : Fin n} {x : Vertex n} {c : C}

theorem partner_marked (hp : Pairs R T) (hx : R i c x) :
    R i c (partner x i (T i (x i))) := by
  obtain ⟨u, _, h⟩ := hp i (x i) c
  apply (h _ (partner_fixed _ _ _)).mpr
  rcases (h x rfl).mp hx with e | e
  · exact Or.inr (congrArg (fun z => partner z i (T i (x i))) e)
  left
  exact (congrArg (fun z => partner z i (T i (x i))) e).trans (partner_involution _ _ _)

theorem pairs_antipodal (hp : Pairs R T) : Antipodal R T := by
  intro y a d ht h
  have h₁ := partner_marked hp h
  rw [ht] at h₁
  exact h₁

theorem same_pair (hp : Pairs R T) {y : Vertex n} (he : x i = y i)
    (hx : R i c x) (hy : R i c y) : x = y ∨ y = partner x i (T i (x i)) := by
  obtain ⟨u, _, h⟩ := hp i (x i) c
  rcases (h x rfl).mp hx with e | e <;> rcases (h y he.symm).mp hy with f | f
  · exact Or.inl (e.trans f.symm)
  · exact Or.inr (f.trans (congrArg (fun z => partner z i (T i (x i))) e.symm))
  · have inv := (congrArg (fun z => partner z i (T i (x i))) e).trans
      (partner_involution _ _ _)
    exact Or.inr (f.trans inv.symm)
  exact Or.inl (e.trans f.symm)

theorem pairs_separated (hs : Shape (marked R) T) (hp : Pairs R T) : Separated R := by
  intro a d y z he hy hz
  rcases same_pair hp he hy hz with e | e
  · exact Or.inl e
  right
  rw [e]
  cases ht : T a (y a) with
  | none =>
    change n - 2 ≤ hamming y (antipode y a)
    rw [hamming_antipode]
    omega
  | some k =>
    exact le_of_eq (hamming_mate y (hs.2 _ _ _ ht).1.symm).symm

/-- A nonexceptional face through a vertex contains a mark of each color. -/
theorem mark_on_face (hp : Pairs R T) (x : Vertex n) (c : C)
    (hji : j ≠ i) (ht : T i (x i) ≠ some j) :
    ∃ y : Vertex n, y i = x i ∧ y j = x j ∧ R i c y := by
  obtain ⟨u, hu, h⟩ := hp i (x i) c
  by_cases e : x j = u j
  · exact ⟨u, hu, e.symm, (h _ hu).mpr (Or.inl rfl)⟩
  have h₁ := (partner_fixed u i (T i (x i))).trans hu
  exact ⟨partner u i (T i (x i)), h₁,
    (partner_changes u hji ht).trans (Bool.eq_not_of_ne e).symm,
    (h _ h₁).mpr (Or.inr rfl)⟩

theorem ordinary_mate_marked (hf : FaceUnique E) (hforce : Forces E R)
    (hp : Pairs R T) (hi : i ∉ marked R x)
    (hj : j ∈ ordinary (T i (x i)) (degreeIndices E x i c)) : R i c (mate x i j) := by
  obtain ⟨hd, ht⟩ := (mem_ordinary _ _ _).mp hj
  obtain ⟨hji, hedge⟩ := mem_degreeIndices.mp hd
  obtain ⟨y, yi, yj, hy⟩ := mark_on_face hp x c hji ht
  rcases hf x y i j c hji.symm yi yj hedge (hforce _ _ _ _ hji.symm hy) with eq | eq
  · exact (hi (mem_marked.mpr ⟨c, eq ▸ hy⟩)).elim
  exact eq ▸ hy

/-- Distinct incident ordinary edges would end in two marks distance two apart. -/
theorem degrees_of_pairs (hn : 5 ≤ n) (hs : Shape (marked R) T) (hp : Pairs R T)
    (hf : FaceUnique E) (hforce : Forces E R) : OrdinaryDegrees E R T := by
  intro y a d ha
  apply card_le_one_iff.mpr
  intro j k hj hk
  by_contra hjk
  have hjm := ordinary_mate_marked hf hforce hp ha hj
  have hkm := ordinary_mate_marked hf hforce hp ha hk
  have hja := (mem_degreeIndices.mp ((mem_ordinary _ _ _).mp hj).1).1
  have hka := (mem_degreeIndices.mp ((mem_ordinary _ _ _).mp hk).1).1
  have he : mate y a j a = mate y a k a := by simp [mate]
  have hd := hamming_mates y hja.symm hka.symm hjk
  rcases pairs_separated hs hp a d _ _ he hjm hkm with eq | far
  · rw [eq, hamming_self] at hd
    omega
  omega

/-- The full-vertex form needs no assumption about a global center. -/
theorem obstruction_at_full (hn : 5 ≤ n) (hs : Shape (marked R) T) (hp : Pairs R T)
    (hu : EdgeUnique E) (hf : FaceUnique E) (hforce : Forces E R)
    (hx : Full (marked R) x) : False :=
  opposite_layer_contradiction hn hs
    (mark_bound hu hforce (degrees_of_pairs hn hs hp hf hforce))
    (agree_of_forces hu hforce) (pairs_antipodal hp) (pairs_separated hs hp) hx

/-- No configuration satisfying the two counts, the layer classification,
and uniformity of one vertex can occur in dimension at least five. -/
theorem obstruction (hn : 5 ≤ n) (hs : Shape (marked R) T) (hp : Pairs R T)
    (hu : EdgeUnique E) (hf : FaceUnique E) (hforce : Forces E R)
    (he : Uniform E x c) : False :=
  contradiction_of_uniform hn hs hu hforce (degrees_of_pairs hn hs hp hf hforce)
    (pairs_antipodal hp) (pairs_separated hs hp) he

end CubeLayer

#print axioms CubeLayer.partner
#print axioms CubeLayer.partner_fixed
#print axioms CubeLayer.partner_changes
#print axioms CubeLayer.partner_involution
#print axioms CubeLayer.Pairs
#print axioms CubeLayer.FaceUnique
#print axioms CubeLayer.partner_marked
#print axioms CubeLayer.pairs_antipodal
#print axioms CubeLayer.same_pair
#print axioms CubeLayer.pairs_separated
#print axioms CubeLayer.mark_on_face
#print axioms CubeLayer.ordinary_mate_marked
#print axioms CubeLayer.degrees_of_pairs
#print axioms CubeLayer.obstruction_at_full
#print axioms CubeLayer.obstruction
