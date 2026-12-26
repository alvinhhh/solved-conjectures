import CubeLayerParity

/-! Marked colors and the distance-`n - 2` edges in a layer. Only edges of
this distance enter the local degree calculation. -/

namespace CubeLayer

open Finset

/-- `R i c x` marks `x` for color `c` in the layer fixing coordinate `i` at `x i`. -/
abbrev LayerMarks (n : ℕ) (C : Type*) := Fin n → C → Vertex n → Prop

/-- No choice of an owner is required on longer edges. -/
abbrev Edges (n : ℕ) (C : Type*) := C → Vertex n → Vertex n → Prop

variable {n : ℕ} {C : Type*}

noncomputable def marked (R : LayerMarks n C) : Marks n := by
  classical
  exact fun x => univ.filter fun i => ∃ c, R i c x

theorem mem_marked {R : LayerMarks n C} {x : Vertex n} {i : Fin n} :
    i ∈ marked R x ↔ ∃ c, R i c x := by
  classical
  simp [marked]

/-- The labels of incident edges fixing `i` and one further coordinate `j`. -/
noncomputable def degreeIndices (E : Edges n C) (x : Vertex n) (i : Fin n) (c : C) :
    Finset (Fin n) := by
  classical
  exact (univ.erase i).filter fun j => E c x (mate x i j)

theorem mem_degreeIndices {E : Edges n C} {x : Vertex n} {i j : Fin n} {c : C} :
    j ∈ degreeIndices E x i c ↔ j ≠ i ∧ E c x (mate x i j) := by
  classical
  simp [degreeIndices]

def EdgeUnique (E : Edges n C) : Prop :=
  ∀ (x : Vertex n) (i j : Fin n) (c d : C), i ≠ j →
    E c x (mate x i j) → E d x (mate x i j) → c = d

def Forces (E : Edges n C) (R : LayerMarks n C) : Prop :=
  ∀ (x : Vertex n) (i j : Fin n) (c : C), i ≠ j → R i c x → E c x (mate x i j)

def Uniform (E : Edges n C) (x : Vertex n) (c : C) : Prop :=
  ∀ i j : Fin n, i ≠ j → E c x (mate x i j)

def OrdinaryDegrees (E : Edges n C) (R : LayerMarks n C) (T : Targets n) : Prop :=
  ∀ (x : Vertex n) (i : Fin n) (c : C), i ∉ marked R x →
    (ordinary (T i (x i)) (degreeIndices E x i c)).card ≤ 1

def Agree (R : LayerMarks n C) : Prop :=
  ∀ (x : Vertex n) (i j : Fin n) (c d : C), i ≠ j → R i c x → R j d x → c = d

def Separated (R : LayerMarks n C) : Prop :=
  ∀ (i : Fin n) (c : C) (x y : Vertex n), x i = y i → R i c x → R i c y →
    x = y ∨ n - 2 ≤ hamming x y

def Antipodal (R : LayerMarks n C) (T : Targets n) : Prop :=
  ∀ (x : Vertex n) (i : Fin n) (c : C), T i (x i) = none →
    R i c x → R i c (antipode x i)

variable {E : Edges n C} {R : LayerMarks n C} {T : Targets n} {x : Vertex n} {c : C}

theorem agree_of_forces (hu : EdgeUnique E) (hf : Forces E R) : Agree R := by
  intro y i j a b hij hi hj
  apply hu y i j a b hij (hf y i j a hij hi)
  rw [mate_swap]
  exact hf y j i b hij.symm hj

/-- The degree count at an unmarked vertex in a parity layer. -/
theorem parity_degree (hd : OrdinaryDegrees E R T) {i : Fin n}
    (hi : i ∉ marked R x) (hp : T i (x i) = none) (a : C) :
    (degreeIndices E x i a).card ≤ 1 := by
  have h := hd x i a hi
  rw [hp] at h
  exact h

/-- In particular, equality at two forces the target to label an incident edge. -/
theorem coordinate_degree (hd : OrdinaryDegrees E R T) {i k : Fin n}
    (hi : i ∉ marked R x) (ht : T i (x i) = some k) (a : C) :
    (degreeIndices E x i a).card ≤ 2 ∧
    ((degreeIndices E x i a).card = 2 → k ∈ degreeIndices E x i a) := by
  have h := hd x i a hi
  rw [ht] at h
  exact (ordinary_small_iff _ _).mp h

theorem full_of_uniform (hn : 5 ≤ n) (hd : OrdinaryDegrees E R T)
    (he : Uniform E x c) : Full (marked R) x := by
  intro i
  by_contra hi
  have hall : degreeIndices E x i c = univ.erase i := by
    ext j
    rw [mem_degreeIndices, mem_erase, and_iff_left (mem_univ j)]
    exact ⟨And.left, fun h => ⟨h, he _ _ h.symm⟩⟩
  have hc : (degreeIndices E x i c).card = n - 1 := by
    rw [hall, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  cases ht : T i (x i) with
  | none =>
    have h := parity_degree hd hi ht c
    omega
  | some k =>
    have h := (coordinate_degree hd hi ht c).1
    omega

/-- Every marked index other than the missing index supplies an incident edge.
For two putative ordinary indices, the shared edge forces their colors to agree. -/
theorem mark_bound (hu : EdgeUnique E) (hf : Forces E R)
    (hd : OrdinaryDegrees E R T) : MarkBound (marked R) T := by
  intro y i hi
  apply card_le_one_iff.mpr
  intro j k hj hk
  by_contra hjk
  obtain ⟨hmj, htj⟩ := (mem_ordinary _ _ _).mp hj
  obtain ⟨hmk, htk⟩ := (mem_ordinary _ _ _).mp hk
  have hji : j ≠ i := fun e => hi (e ▸ hmj)
  have hki : k ≠ i := fun e => hi (e ▸ hmk)
  obtain ⟨a, ha⟩ := mem_marked.mp hmj
  obtain ⟨b, hb⟩ := mem_marked.mp hmk
  have eq := agree_of_forces hu hf y j k a b hjk ha hb
  subst b
  have ej : E a y (mate y i j) := by
    rw [mate_swap]
    exact hf y j i a hji ha
  have ek : E a y (mate y i k) := by
    rw [mate_swap]
    exact hf y k i a hki hb
  exact hjk (card_le_one_iff.mp (hd y i a hi)
    ((mem_ordinary _ _ _).mpr ⟨mem_degreeIndices.mpr ⟨hji, ej⟩, htj⟩)
    ((mem_ordinary _ _ _).mpr ⟨mem_degreeIndices.mpr ⟨hki, ek⟩, htk⟩))

/-- The antipode inherits a mark of the original color in every other layer. -/
theorem antipode_transport (hn : 5 ≤ n) (hs : Shape (marked R) T)
    (hb : MarkBound (marked R) T) (ha : Agree R) (hp : Antipodal R T)
    (hx : Full (marked R) x) {i k : Fin n} (hik : i ≠ k) (hi : R i c x) :
    R k c (antipode x i) := by
  have h₁ := hp x i c (through_parity hn hs hb hx i) hi
  have h₂ := (global_parity hn hs hb hx (antipode x i) i).mp (mem_marked.mpr ⟨c, h₁⟩)
  have h₃ := (global_parity hn hs hb hx (antipode x i) k).mpr h₂
  obtain ⟨d, hd⟩ := mem_marked.mp h₃
  rw [ha _ i k c d hik h₁ hd]
  exact hd

/-- Two different layer antipodes are on the same side of a third layer.
Their distance is two, too small for distinct marks of a single color. -/
theorem opposite_layer_contradiction (hn : 5 ≤ n) (hs : Shape (marked R) T)
    (hb : MarkBound (marked R) T) (ha : Agree R) (hp : Antipodal R T)
    (hd : Separated R) (hx : Full (marked R) x) : False := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨j, ji, _, _, _⟩ := outside_four hn i i i i
  obtain ⟨k, ki, kj, _, _⟩ := outside_four hn i j i j
  obtain ⟨a, hi⟩ := mem_marked.mp (hx i)
  obtain ⟨b, hj⟩ := mem_marked.mp (hx j)
  have e := ha x i j a b ji.symm hi hj
  subst b
  have h₁ := antipode_transport hn hs hb ha hp hx ki.symm hi
  have h₂ := antipode_transport hn hs hb ha hp hx kj.symm hj
  have he : antipode x i k = antipode x j k := by simp [antipode, ki, kj]
  have hdist := hamming_antipodes x ji.symm
  rcases hd k a _ _ he h₁ h₂ with eq | far
  · rw [eq, hamming_self] at hdist
    omega
  omega

theorem contradiction_of_uniform (hn : 5 ≤ n) (hs : Shape (marked R) T)
    (hu : EdgeUnique E) (hf : Forces E R) (hd : OrdinaryDegrees E R T)
    (hp : Antipodal R T) (hsep : Separated R) (he : Uniform E x c) : False :=
  opposite_layer_contradiction hn hs (mark_bound hu hf hd) (agree_of_forces hu hf)
    hp hsep (full_of_uniform hn hd he)

end CubeLayer

#print axioms CubeLayer.LayerMarks
#print axioms CubeLayer.Edges
#print axioms CubeLayer.marked
#print axioms CubeLayer.mem_marked
#print axioms CubeLayer.degreeIndices
#print axioms CubeLayer.mem_degreeIndices
#print axioms CubeLayer.EdgeUnique
#print axioms CubeLayer.Forces
#print axioms CubeLayer.Uniform
#print axioms CubeLayer.OrdinaryDegrees
#print axioms CubeLayer.Agree
#print axioms CubeLayer.Separated
#print axioms CubeLayer.Antipodal
#print axioms CubeLayer.agree_of_forces
#print axioms CubeLayer.parity_degree
#print axioms CubeLayer.coordinate_degree
#print axioms CubeLayer.full_of_uniform
#print axioms CubeLayer.mark_bound
#print axioms CubeLayer.antipode_transport
#print axioms CubeLayer.opposite_layer_contradiction
#print axioms CubeLayer.contradiction_of_uniform
