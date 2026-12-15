import ActionExtend

namespace ActionTable
open Classical
variable {I J X : Type}

def Local (R : Table I X) : Prop := ∀ i j, Closed (fun a b => R i a j b)

/-- Install the diagonal equalities and both orientations of each constraint. -/
def initial (R : Table I X) : Table I X := fun i a j b =>
  (i = j → a = b) ∧ R i a j b ∧ R j b i a

theorem initial_ok {R : Table I X} (h : Local R) : Regular (initial R) := by
  refine ⟨fun _ _ _ _ e => ⟨fun t => (e.1 t.symm).symm,e.2.2,e.2.1⟩,
    fun _ _ _ e => e.1 rfl,?_⟩
  intro i j a b c d e f x y z
  exact ⟨fun t => by rw [x.1 t,y.1 t,z.1 t], h i j x.2.1 y.2.1 z.2.1,
    h j i x.2.2 y.2.2 z.2.2⟩

theorem fits_initial {R : Table I X} {v : I → X} : Fits (initial R) v ↔ Fits R v :=
  ⟨fun h i j => (h i j).2.1,fun h i j => ⟨fun e => congrArg v e,h i j,h j i⟩⟩

def Exact (T : Table I X) : Prop := Regular T ∧
  ∀ i a j b, T i a j b → ∃ v, Fits T v ∧ v i = a ∧ v j = b

theorem normalize_exact [Finite I] [Finite X] {R : Table I X} (hr : Regular R) :
    Exact (normalize R) := by
  refine ⟨regular_normalize hr,?_⟩
  intro i a j b e
  obtain ⟨v,hv,rfl,rfl⟩ := (support hr i a j b).mp e
  exact ⟨v,fits_normalize.mpr hv,rfl,rfl⟩

theorem exact_ext {T U : Table I X} (ht : Exact T) (hu : Exact U)
    (he : ∀ v, Fits T v ↔ Fits U v) : T = U := by
  funext i a j b
  apply propext
  constructor
  · intro h
    obtain ⟨v,hv,rfl,rfl⟩ := ht.2 i a j b h
    exact (he v).mp hv i j
  · intro h
    obtain ⟨v,hv,rfl,rfl⟩ := hu.2 i a j b h
    exact (he v).mpr hv i j

def outer (T : Table (I ⊕ J) X) : Table I X := fun i a j b =>
  T (.inl i) a (.inl j) b

theorem exact_outer {T : Table (I ⊕ J) X} (ht : Exact T) : Exact (outer T) := by
  refine ⟨⟨fun _ _ _ _ e => ht.1.1 _ _ _ _ e, fun i a b e => ht.1.2.1 (.inl i) a b e,
    fun i j => ht.1.2.2 (.inl i) (.inl j)⟩, ?_⟩
  intro i a j b e
  obtain ⟨v,hv,p,q⟩ := ht.2 _ _ _ _ e
  exact ⟨fun i => v (.inl i),fun i j => hv (.inl i) (.inl j),p,q⟩

theorem eliminate [Fintype I] [Fintype J] [Fintype X] {R : Table (I ⊕ J) X} (hr : Regular R)
    (embed : J → I) (v : I → X) :
    Fits (outer (normalize R)) v ↔ ∃ w : J → X, Fits R (Sum.elim v w) := by
  classical
  constructor
  · intro hv
    by_cases hh : Nonempty I
    · let z := Sum.elim v (v ∘ embed)
      let s : Set (I ⊕ J) := Set.range Sum.inl
      have hs : s.Nonempty := ⟨.inl hh.some,hh.some,rfl⟩
      have hp : Part (normalize R) s z := by
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact hv i j
      obtain ⟨u,he,hu⟩ := extend (regular_normalize hr) (stable R) hs hp Finset.univ
      have eq : Sum.elim v (fun x => u (.inr x)) = u := by
        funext x
        cases x with
        | inl i => exact (he _ ⟨i,rfl⟩).symm
        | inr => rfl
      refine ⟨fun x => u (.inr x),?_⟩
      rw [eq]
      exact fits_normalize.mp (fun i j => hu i (by simp) j (by simp))
    · refine ⟨v ∘ embed,fun i _ => ?_⟩
      exact (hh ⟨Sum.elim id embed i⟩).elim
  · rintro ⟨w,hw⟩
    exact fun i j => (fits_normalize.mpr hw) (.inl i) (.inl j)

abbrev PairTable (X : Type) := Table (X ⊕ X) X

def put (f : I → J) (T : Table I X) : Table J X :=
  fun i a j b => ∀ p q, f p = i → f q = j → T p a q b

private theorem local_put {T : Table I X} (h : Regular T) (f : I → J) :
    Local (put f T) := by
  intro i j a b c d e g x y z p q r s
  exact h.2.2 p q (x p q r s) (y p q r s) (z p q r s)

private theorem fits_put {T : Table I X} {f : I → J} {z : J → X} :
    Fits (put f T) z ↔ Fits T (z ∘ f) := by
  constructor
  · exact fun h p q => h _ _ p q rfl rfl
  · rintro h _ _ p q rfl rfl
    exact h p q

def glue (T U : PairTable X) : Table ((X ⊕ X) ⊕ X) X :=
  fun i a j b =>
    put (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) T i a j b ∧
    put (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) U i a j b

theorem glue_ok {T U : PairTable X} (ht : Exact T) (hu : Exact U) :
    Regular (initial (glue T U)) := by
  apply initial_ok
  intro i j a b c d e f x y z
  exact ⟨local_put ht.1 _ i j x.1 y.1 z.1,local_put hu.1 _ i j x.2 y.2 z.2⟩

/-- Application order. Join the two tables at the common middle layer,
    run the local consistency test, then read just the two outer layers. -/
noncomputable def product [Fintype X] (T U : PairTable X) : PairTable X :=
  outer (normalize (initial (glue T U)))

theorem product_exact [Fintype X] {T U : PairTable X} (ht : Exact T) (hu : Exact U) :
    Exact (product T U) := exact_outer (normalize_exact (glue_ok ht hu))

theorem product_spec [Fintype X] {T U : PairTable X} (ht : Exact T) (hu : Exact U)
    (x z : X → X) :
    Fits (product T U) (Sum.elim x z) ↔
      ∃ y : X → X, Fits T (Sum.elim x y) ∧ Fits U (Sum.elim y z) := by
  rw [product,eliminate (glue_ok ht hu) Sum.inl]
  apply exists_congr
  intro y
  rw [fits_initial]
  let u := Sum.elim (Sum.elim x z) y
  let f : X ⊕ X → (X ⊕ X) ⊕ X := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let g : X ⊕ X → (X ⊕ X) ⊕ X := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  have e : u ∘ f = Sum.elim x y := by funext p; cases p <;> rfl
  have d : u ∘ g = Sum.elim y z := by funext p; cases p <;> rfl
  rw [← e,← d,← fits_put,← fits_put]
  exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
    fun h i j => ⟨h.1 i j,h.2 i j⟩⟩

end ActionTable

#print axioms ActionTable.initial_ok
#print axioms ActionTable.fits_initial
#print axioms ActionTable.normalize_exact
#print axioms ActionTable.exact_ext
#print axioms ActionTable.exact_outer
#print axioms ActionTable.eliminate
#print axioms ActionTable.glue_ok
#print axioms ActionTable.product_exact
#print axioms ActionTable.product_spec
