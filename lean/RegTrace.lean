import RegChain

/-!
# A presentation of the domain constraints of a word

The equations on the source are pulled back through each prefix. The
product of the parameters alone would forget some of these equations.
-/

namespace RegChain

open InnerMatrix

def rev {S : Type} (G : Graph S) : Graph S := ⟨fun x y => G.rel y x⟩

private theorem reverse_step {S : Type} [Monoid S] {g h x y : S}
    (w : (phi g h).rel x y) : (phi h g).rel y x := by
  obtain ⟨hl,hr,rfl⟩ := w
  refine ⟨?_,?_,?_⟩
  · calc
      h * g * (h * x * g) = h * (g * h * x) * g := by simp only [mul_assoc]
      _ = _ := by rw [hl]
  · calc
      h * x * g * (h * g) = h * (x * (g*h)) * g := by simp only [mul_assoc]
      _ = _ := by rw [hr]
  · calc
      g * (h * x * g) * h = (g*h*x)*(g*h) := by simp only [mul_assoc]
      _ = _ := by rw [hl,hr]

theorem rev_mem {S : Type} [Monoid S] {G : Graph S} (hG : G ∈ Inn S) :
    rev G ∈ Inn S := by
  induction hG using Submonoid.closure_induction with
  | mem G h =>
    obtain ⟨g,k,rfl⟩ := h
    apply Submonoid.subset_closure
    refine ⟨k,g,Graph.ext ?_⟩
    funext x y
    exact propext ⟨reverse_step, reverse_step⟩
  | one =>
    have h : rev (1 : Graph S) = 1 := Graph.ext (funext fun _ =>
      funext fun _ => propext eq_comm)
    rw [h]
    exact (Inn S).one_mem
  | mul G H _ _ hG hH =>
    have h : rev (G*H) = rev H * rev G := by
      apply Graph.ext
      funext x y
      apply propext
      exact ⟨fun ⟨z,hz⟩ => ⟨z,hz.symm⟩,fun ⟨z,hz⟩ => ⟨z,hz.symm⟩⟩
    rw [h]
    exact (Inn S).mul_mem hH hG

variable {X : Type} [LinearOrder X] [OrderBot X] {b : Prop}

structure Trace (G : Graph (M b X)) (R : Set X) (s : M b X) (E : X → X → Prop) :
    Prop where
  fixed : FixAll R s
  smaller : ∀ i, i ∉ R → ∃ j, j < i ∧ E i j
  cuts : b → ∀ i j, E i j → i ≠ ⊥ → j ≠ ⊥ → ∀ r ∈ R, (r ≤ i ↔ r ≤ j)
  alone : ∀ z ∈ R, z ≠ ⊥ → ¬Spare b R z → ∀ i j, E i j → (i = z ↔ j = z)
  image : ∀ x y, G.rel x y → Set.range (atPt x) = Set.range (atPt y)
  spec : ∀ x y, G.rel x y ↔
    (∀ i, atPt x i ∈ R) ∧ (∀ i j, E i j → atPt x i = atPt x j) ∧ x*s = y

private def roots (g h : M b X) := {i | atPt (g*h) i = i}

private theorem step_spec (g h x y : M b X) :
    (phi g h).rel x y ↔
    (∀ i, atPt x i ∈ roots g h) ∧
    (∀ i j, atPt (g*h) i = j → atPt x i = atPt x j) ∧ x*g = y := by
  have hx (hr : ∀ i, atPt x i ∈ roots g h) : h*x = x := by
    apply ext
    intro i
    exact ((mul_fix g h _).mp (hr i)).2
  constructor
  · rintro ⟨hl,hr,ho⟩
    have hR : ∀ i, atPt x i ∈ roots g h := fun i =>
      congrArg (fun z => atPt z i) hl
    refine ⟨hR,?_,by rwa [hx hR] at ho⟩
    rintro i j rfl
    exact congrArg (fun z => atPt z i) hr.symm
  · rintro ⟨hR,hE,hxy⟩
    exact ⟨ext hR,ext (fun i => (hE i _ rfl).symm),by rw [hx hR,hxy]⟩

private theorem step_trace (g h : M b X) :
    Trace (phi g h) (roots g h) g (fun i j => atPt (g*h) i = j) := by
  refine ⟨fun i hi => ((mul_fix g h i).mp hi).1, ?_, ?_, ?_, ?_,step_spec g h⟩
  · exact fun i hi => ⟨_,lt_of_le_of_ne (down (g*h) i) hi,rfl⟩
  · intro hb i j he _ hj r hr
    subst j
    exact (cut (A := roots g h) hb (fun _ h => h) hr hj).symm
  · intro z hz hn hs i j he
    subst j
    exact (isolated (s := g*h) (fun _ h => h) hz hn hs i).symm
  · intro x y he
    have hr := he.2.1
    obtain ⟨_,_,rfl⟩ := (step_spec g h x y).mp he
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨atPt h i,congrArg (fun z => atPt z i) hr⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨atPt g i,rfl⟩

private def appendEdges (s : M b X) (E F : X → X → Prop) (i j : X) : Prop :=
  E i j ∨ ∃ u v, F u v ∧ atPt s u = i ∧ atPt s v = j

private theorem Trace.product {G H : Graph (M b X)} {R T : Set X}
    {s t : M b X} {E F : X → X → Prop} (a : Trace G R s E) (d : Trace H T t F) :
    Trace (G*H) (R ∩ T) (s*t) (appendEdges s E F) := by
  have hs : FixAll (R ∩ T) s := fun i hi => a.fixed i hi.1
  refine ⟨fun i hi => (mul_fix s t i).mpr ⟨hs i hi,d.fixed i hi.2⟩, ?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases hr : i ∈ R
    · obtain ⟨j,hj,e⟩ := d.smaller i (fun ht => hi ⟨hr,ht⟩)
      exact ⟨_,(down s j).trans_lt hj,Or.inr ⟨i,j,e,a.fixed i hr,rfl⟩⟩
    · obtain ⟨j,hj,e⟩ := a.smaller i hr
      exact ⟨j,hj,Or.inl e⟩
  · intro hb i j he hi hj r hr
    rcases he with e | ⟨u,v,e,rfl,rfl⟩
    · exact a.cuts hb i j e hi hj r hr.1
    have hu : u ≠ ⊥ := fun h => hi (by rw [h,at_bot])
    have hv : v ≠ ⊥ := fun h => hj (by rw [h,at_bot])
    exact (cut hb hs hr hi).trans ((d.cuts hb u v e hu hv r hr.2).trans
      (cut hb hs hr hj).symm)
  · intro z hz hn hsp i j he
    rcases he with e | ⟨u,v,e,rfl,rfl⟩
    · exact a.alone z hz.1 hn (fun h => hsp (h.restrict Set.inter_subset_left)) i j e
    have h := d.alone z hz.2 hn (fun h => hsp (h.restrict Set.inter_subset_right)) u v e
    exact (isolated hs hz hn hsp u).trans (h.trans (isolated hs hz hn hsp v).symm)
  · rintro x y ⟨z,hg,hh⟩
    exact (a.image _ _ hg).trans (d.image _ _ hh)
  · intro x y
    constructor
    · rintro ⟨z,hg,hh⟩
      have he := a.image x z hg
      obtain ⟨hr,e,rfl⟩ := (a.spec _ _).mp hg
      obtain ⟨ht,f,hxy⟩ := (d.spec _ _).mp hh
      refine ⟨fun i => ⟨hr i,?_⟩,?_,by rwa [← mul_assoc]⟩
      · obtain ⟨j,hj⟩ := (show atPt x i ∈ Set.range (atPt (x*s)) from
          he ▸ (Set.mem_range_self i : atPt x i ∈ Set.range (atPt x)))
        exact hj ▸ ht j
      · intro i j h
        rcases h with h | ⟨u,v,h,rfl,rfl⟩
        · exact e i j h
        · exact f u v h
    · rintro ⟨hr,e,hxy⟩
      refine ⟨x*s,(a.spec _ _).mpr ⟨fun i => (hr i).1,
        fun i j h => e i j (Or.inl h),rfl⟩,(d.spec _ _).mpr
        ⟨fun i => (hr (atPt s i)).2,fun i j h => e _ _ (Or.inr ⟨i,j,h,rfl,rfl⟩),
          by rwa [mul_assoc]⟩⟩

theorem has_trace {G : Graph (M b X)} (hG : G ∈ Inn (M b X)) :
    ∃ R s E, Trace G R s E := by
  induction hG using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨g,h,rfl⟩ := h
    exact ⟨_,_,_,step_trace g h⟩
  | one =>
    refine ⟨Set.univ,1,fun _ _ => False, fun _ _ => rfl,
      fun i h => (h (Set.mem_univ i)).elim,fun _ _ _ h => h.elim,
      fun _ _ _ _ _ _ h => h.elim,fun x y h => congrArg (fun u => Set.range (atPt u)) h,?_⟩
    intro x y
    exact ⟨fun h => ⟨fun _ => Set.mem_univ _,fun _ _ he => he.elim,(mul_one _).trans h⟩,
      fun h => (mul_one _).symm.trans h.2.2⟩
  | mul _ _ _ _ h k =>
    obtain ⟨_,_,_,a⟩ := h
    obtain ⟨_,_,_,d⟩ := k
    exact ⟨_,_,_,a.product d⟩

end RegChain
