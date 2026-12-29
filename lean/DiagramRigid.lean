import DiagramNames

/-!
# Testing a local ambiguity on the entire corner

A rank-one probe detects every possible change of labels in the partition
monoid. This uses agreement at smaller ranks, not merely on one rectangle.
-/

namespace DiagramInner
open InnerMatrix DiagramTest

variable {S : Type} [Monoid S] [Reflect S]

/-- The simultaneous right multiplier acts trivially on the whole corner. -/
def Silent (e z : S) : Prop := LocalUnit e z ∧ ∀ t, z * t * rev z = e * t * e

theorem Silent.central {e z : S} (h : Silent e z) : Central e z := by
  refine ⟨h.1,fun k hk => ?_⟩
  have q := congrArg (· * z) (h.2 k)
  rw [mul_assoc (z * k),h.1.1,mul_assoc,right_support hk.1,
    left_support hk.2,right_support hk.1] at q
  exact q.symm

namespace Panel

private theorem inserted (A : Panel S) (a b t : S) :
    A.value (a * t * rev b) = A.top.go * a * t * rev (A.bot.go * b) := by
  simp only [value, turn, mul_assoc]

theorem silent_of_equal {A B : Panel S} {e z : S} (h : A.graph = B.graph)
    (live : A.live e) (hz : LocalUnit e z) (u : A.top.agrees B.top e z)
    (v : A.bot.agrees B.bot e z) : Silent e z := by
  refine ⟨hz,fun t => ?_⟩
  obtain ⟨a,b,ha,hb⟩ := live
  have k : A.allowed (a * t * rev b) := by
    refine ⟨A.top.ideal _ _ (A.top.ideal _ t ha.2),?_⟩
    rw [turn,twice]
    exact A.bot.ideal _ _ hb.2
  have q : A.graph.rel (a * t * rev b) (A.value (a * t * rev b)) := ⟨k,rfl⟩
  rw [h] at q
  have eqv := q.2
  rw [B.inserted,A.inserted,u _ ha,v _ hb,turn (A.bot.go * b) z] at eqv
  let p := A.top.go * a
  let r := A.bot.go * b
  have hp : rev p * p = e := ha.image
  have hr : rev r * r = e := hb.image
  change p * z * t * (rev z * rev r) = p * t * rev r at eqv
  have out := congrArg (fun x => rev p * x * r) eqv
  change rev p * (p * z * t * (rev z * rev r)) * r = rev p * (p * t * rev r) * r at out
  simp only [← mul_assoc, hp, left_support hz.2] at out
  have hrev : rev z * e = rev z := right_support (by rw [twice,hz.2])
  rw [mul_assoc _ (rev r),hr,mul_assoc _ (rev r),hr,
    mul_assoc (z*t),hrev] at out
  exact out

/-- Exact frame agreement when no local ambiguity survives. -/
def exactOn (E : S → Prop) (A B : Panel S) : Prop :=
  (∀ e, E e → ∀ a b, A.rect e a b ↔ B.rect e a b) ∧
  ∀ e, E e → ∀ a b, A.rect e a b →
    B.top.go * a = A.top.go * a ∧ B.bot.go * b = A.bot.go * b

theorem rigid_kernel {E : S → Prop} (hE : Sources E)
    (rigid : ∀ e z : S, E e → Silent e z → z = e) (A B : Panel S) :
    A.graph = B.graph ↔ A.exactOn E B := by
  constructor
  · intro h
    have hs := (kernel_on hE A B).mp h
    refine ⟨hs.1,fun e he a b hab => ?_⟩
    have live : A.live e := ⟨a,b,hab⟩
    obtain ⟨z,hz,u,v⟩ := hs.2 e he live
    have heq := rigid e z he (silent_of_equal h live hz.1 u v)
    rw [u _ hab.1,v _ hab.2,heq,right_support hab.1.image,right_support hab.2.image]
    exact ⟨rfl,rfl⟩
  · intro h
    apply Graph.ext
    funext x y
    apply propext
    obtain ⟨e,a,b,he,ha,hb,rfl⟩ := hE x
    change (A.allowed (a * rev b) ∧ A.value (a * rev b) = y) ↔
      (B.allowed (a * rev b) ∧ B.value (a * rev b) = y)
    rw [A.allowed_pair ha hb,B.allowed_pair ha hb,← h.1 e he a b]
    refine and_congr_right fun hab => ?_
    obtain ⟨hu,hv⟩ := h.2 _ he _ _ hab
    rw [A.value_pair,B.value_pair,hu,hv]

end Panel

variable {X : Type}

/-- The partition with one transversal edge and singleton blocks elsewhere. -/
def probe (i : X) : Partition X where
  val := ⟨fun x y => x i ↔ y i⟩
  property := by
    refine ⟨fun _ _ h => not_congr h,?_⟩
    intro I x y h
    exact exists_congr h

private theorem monochrome (z : Partition X) (c : Prop) :
    z.val.rel (fun _ => c) (fun _ => c) := by
  have hu : Closed z.val := z.property
  have h := admits_of_respects hu (fun _ => c) (fun _ _ _ => Iff.rfl)
  exact h

theorem probe_rigid {e z : Partition X} (hu : LocalUnit e z)
    (h : ∀ i : X, z * probe i * rev z = e * probe i * e) : z = e := by
  have symm : ∀ {p q}, e.val.rel p q → e.val.rel q p := by
    intro p q hpq
    rw [← hu.2] at hpq ⊢
    obtain ⟨c,hp,hq⟩ := hpq
    exact ⟨c,hq,hp⟩
  have inc : ∀ {x y}, z.val.rel x y → e.val.rel x y := by
    intro x y hxy
    have hx : e.val.rel x x := by rw [← hu.2]; exact ⟨y,hxy,hxy⟩
    have hy : e.val.rel y y := by rw [← hu.1]; exact ⟨x,hxy,hxy⟩
    have cross : ∀ i j : X, (partitionOf e.val).r (.inl i) (.inr j) → (x i ↔ y j) := by
      intro i j hi
      let c : X → Prop := fun _ => y j
      have hp : (z * probe j * rev z).val.rel x c :=
        ⟨c,⟨y,hxy,Iff.rfl⟩,monochrome z (y j)⟩
      rw [h] at hp
      obtain ⟨b,⟨a,ha,hab⟩,hb⟩ := hp
      have h₁ : x i ↔ a j := hi (paint x a) ha
      have h₂ : y j ↔ b j := hi (paint c b) (symm hb)
      exact h₁.trans (Iff.trans hab h₂.symm)
    have he : Closed e.val := e.property
    apply show Admits e.val (paint x y) → e.val.rel x y from fun u => u
    apply admits_of_respects he
    rintro (i|i) (j|j) hij
    · exact hij (paint x x) hx
    · exact cross i j hij
    · exact (cross j i ((partitionOf e.val).iseqv.symm hij)).symm
    · exact hij (paint y y) hy
  apply Subtype.ext
  apply Graph.ext
  funext x y
  apply propext
  refine ⟨inc,fun hxy => ?_⟩
  have h' := hxy
  rw [← hu.2] at h'
  obtain ⟨c,ha,hb⟩ := h'
  have hy : z.val.rel y c := hb
  have m : (z * e).val.rel x y := ⟨c,ha,symm (inc hy)⟩
  rwa [right_support hu.1] at m

theorem partition_rigid {e z : Partition X} (h : Silent e z) : z = e :=
  probe_rigid h.1 (fun i => h.2 (probe i))

theorem partition_kernel {E : Partition X → Prop} (hE : Sources E) (A B : Panel (Partition X)) :
    A.graph = B.graph ↔ A.exactOn E B :=
  Panel.rigid_kernel hE (fun _ _ _ h => partition_rigid h) A B

theorem Cover.partition_names {M : Type} [Monoid M] (C : Cover M (Partition X))
    {E : Partition X → Prop} (hE : Sources E) (A B : Form M) :
    C.name A = C.name B ↔ (C.form A).exactOn E (C.form B) := by
  rw [← partition_kernel hE,← C.read_injective.eq_iff,← C.lift_injective.eq_iff]
  exact Iff.rfl

end DiagramInner
