import DiagramNames

/-!
# The zero-parameter quotient

In a nonnegative twist one can collapse the ideal of strictly positive
layers to zero without changing the partial inner automorphism monoid.
The base monoid need not have a reflection.
-/

open InnerMatrix DiagramTest

namespace DiagramInner.Count

variable {T : Type} [Monoid T] (K : Count T)

inductive Ground (_cost : Count T) where
  | zero
  | point (x : T)

open Ground

def erase (x : K.Twist) : K.Ground :=
  if x.count = 0 then point x.shape else zero

def sectionAt : K.Ground → K.Twist
  | zero => ⟨1,1⟩
  | point x => ⟨x,0⟩

theorem erase_section (x : K.Ground) : K.erase (K.sectionAt x) = x := by
  cases x <;> rfl

theorem erase_surjective : Function.Surjective K.erase :=
  fun x => ⟨K.sectionAt x,K.erase_section x⟩

def join : K.Ground → K.Ground → K.Ground
  | point x, point y => if K.cost x y = 0 then point (x*y) else zero
  | _, _ => zero

private theorem erase_join (a b : K.Twist) : K.erase (a*b) = K.join (K.erase a) (K.erase b) := by
  change (if a.count+b.count+K.cost a.shape b.shape = 0 then point (a.shape*b.shape) else zero) =
    K.join (K.erase a) (K.erase b)
  by_cases ha : a.count = 0
  · by_cases hb : b.count = 0
    · simp only [erase,ha,hb,zero_add,ite_true,join]
    · have hn : a.count+b.count+K.cost a.shape b.shape ≠ 0 := by omega
      simp only [hn,ite_false]
      simp only [erase,ha,hb,ite_false,ite_true,join]
  · have hn : a.count+b.count+K.cost a.shape b.shape ≠ 0 := by omega
    simp only [erase,ha,hn,ite_false,join]

instance groundMonoid : Monoid K.Ground where
  one := point 1
  mul := K.join
  one_mul x := by
    obtain ⟨a,rfl⟩ := K.erase_surjective x
    change K.join (K.erase 1) (K.erase a) = _
    rw [← K.erase_join,one_mul]
  mul_one x := by
    obtain ⟨a,rfl⟩ := K.erase_surjective x
    change K.join (K.erase a) (K.erase 1) = _
    rw [← K.erase_join,mul_one]
  mul_assoc x y z := by
    obtain ⟨a,rfl⟩ := K.erase_surjective x
    obtain ⟨b,rfl⟩ := K.erase_surjective y
    obtain ⟨c,rfl⟩ := K.erase_surjective z
    change K.join (K.join (K.erase a) (K.erase b)) (K.erase c) =
      K.join (K.erase a) (K.join (K.erase b) (K.erase c))
    simp only [← K.erase_join,mul_assoc]

theorem erase_mul (a b : K.Twist) : K.erase (a*b) = K.erase a * K.erase b := K.erase_join a b

instance finite_ground [Finite T] : Finite K.Ground := by
  refine Finite.of_injective
    (fun x : K.Ground => match x with
      | zero => (none : Option T)
      | point a => some a) ?_
  intro x y h
  cases x <;> cases y <;> simp_all

private theorem zero_left (x : K.Ground) : zero * x = zero := by cases x <;> rfl
private theorem zero_right (x : K.Ground) : x * zero = zero := by cases x <;> rfl

def attach (R : Graph T) : Graph K.Ground where
  rel x y := match x, y with
    | zero, zero => True
    | point a, point b => R.rel a b
    | _, _ => False

theorem attach_one : K.attach 1 = 1 := by
  apply Graph.ext
  funext x y
  cases x <;> cases y <;> simp [attach,show (1 : Graph K.Ground).rel = Eq from rfl,
    show (1 : Graph T).rel = Eq from rfl]

theorem attach_mul (R S : Graph T) : K.attach (R*S) = K.attach R * K.attach S := by
  apply Graph.ext
  funext x y
  apply propext
  change _ ↔ ∃ z, (K.attach R).rel x z ∧ (K.attach S).rel z y
  cases x <;> cases y
  · exact ⟨fun _ => ⟨zero,trivial,trivial⟩,fun _ => trivial⟩
  · refine ⟨False.elim,?_⟩
    rintro ⟨_ | z,h,k⟩
    · exact k
    · exact h
  · refine ⟨False.elim,?_⟩
    rintro ⟨_ | z,h,k⟩
    · exact h
    · exact k
  · constructor
    · rintro ⟨z,h,k⟩
      exact ⟨point z,h,k⟩
    · rintro ⟨_ | z,h,k⟩
      · exact False.elim h
      · exact ⟨z,h,k⟩

theorem attach_injective : Function.Injective K.attach := by
  intro R S h
  apply Graph.ext
  funext x y
  exact congrArg (fun g : Graph K.Ground => g.rel (point x) (point y)) h

def slice (R : Graph K.Twist) : Graph T :=
  ⟨fun x y => R.rel ⟨x,0⟩ ⟨y,0⟩⟩

theorem slice_lift (R : Graph T) : K.slice (K.cover.lift R) = R := by
  apply Graph.ext
  funext x y
  exact propext (show (R.rel x y ∧ (0 : ℕ) = 0) ↔ R.rel x y from and_iff_left rfl)

private theorem erase_point (a : K.Twist) (x : T) :
    K.erase a = point x ↔ a = ⟨x,0⟩ := by
  obtain ⟨y,i⟩ := a
  cases i <;> simp [erase]

theorem slice_atom (g h : K.Twist) (x y : T) :
    (K.slice (phi g h)).rel x y ↔
    (phi (K.erase g) (K.erase h)).rel (point x) (point y) := by
  let a : K.Twist := ⟨x,0⟩
  change (g*h*a = a ∧ a*(g*h) = a ∧ h*a*g = ⟨y,0⟩) ↔
    K.erase g*K.erase h * K.erase a = point x ∧
    K.erase a*(K.erase g*K.erase h) = point x ∧
    K.erase h*K.erase a*K.erase g = point y
  simp only [← K.erase_mul,K.erase_point]
  exact Iff.rfl

theorem attach_atom (g h : K.Twist) :
    K.attach (K.slice (phi g h)) = phi (K.erase g) (K.erase h) := by
  apply Graph.ext
  funext x y
  apply propext
  cases x <;> cases y
  · exact ⟨fun _ => ⟨K.zero_right _,K.zero_left _,by rw [K.zero_right,K.zero_left]⟩,fun _ => trivial⟩
  · refine ⟨False.elim,?_⟩
    rintro ⟨_,_,e⟩
    rw [K.zero_right,K.zero_left] at e
    contradiction
  · refine ⟨False.elim,?_⟩
    rintro ⟨a,b,e⟩
    have f := (InnerCuts.backwards _ _ _ ⟨a,b⟩).2
    rw [e,K.zero_right,K.zero_left] at f
    contradiction
  · exact K.slice_atom _ _ _ _

private theorem lift_atom (g h : K.Twist) :
    K.cover.lift (K.slice (phi g h)) = phi g h := by
  apply Graph.ext
  funext x y
  apply propext
  let a : K.Twist := ⟨x.shape,0⟩
  let b : K.Twist := ⟨y.shape,0⟩
  have top : g*h*a = a ↔ g*h*x = x :=
    (K.cover.upper_iff (g*h) a).symm.trans (K.cover.upper_iff (g*h) x)
  have bot : a*(g*h) = a ↔ x*(g*h) = x :=
    (K.cover.lower_iff (g*h) a).symm.trans (K.cover.lower_iff (g*h) x)
  change ((g*h*a = a ∧ a*(g*h) = a ∧ h*a*g = b) ∧ x.count = y.count) ↔
    (g*h*x = x ∧ x*(g*h) = x ∧ h*x*g = y)
  constructor
  · rintro ⟨⟨l,r,e⟩,hd⟩
    refine ⟨top.mp l,bot.mp r,K.cover.separates ?_
      ((K.cover.depth_fixed (top.mp l) (bot.mp r)).trans hd)⟩
    exact congrArg Twist.shape e
  · rintro ⟨l,r,e⟩
    refine ⟨⟨top.mpr l,bot.mpr r,K.cover.separates ?_
      (K.cover.depth_fixed (top.mpr l) (bot.mpr r))⟩,?_⟩
    · exact congrArg Twist.shape e
    · exact (K.cover.depth_fixed l r).symm.trans (congrArg Twist.count e)

theorem across {R : Graph K.Twist} (hr : R ∈ Inn K.Twist) :
    K.cover.lift (K.slice R) = R ∧ K.attach (K.slice R) ∈ Inn K.Ground := by
  induction hr using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨g,h,rfl⟩ := h
    rw [K.lift_atom,K.attach_atom]
    exact ⟨rfl,Submonoid.subset_closure ⟨_,_,rfl⟩⟩
  | one =>
    have he : K.slice 1 = 1 := by rw [← K.cover.lift_one,K.slice_lift]
    rw [he,K.cover.lift_one,K.attach_one]
    exact ⟨rfl,(Inn K.Ground).one_mem⟩
  | mul A B _ _ ia ib =>
    have he : K.slice (A*B) = K.slice A * K.slice B := by
      have ht := K.cover.lift_mul (K.slice A) (K.slice B)
      rw [ia.1,ib.1] at ht
      exact (congrArg K.slice ht.symm).trans (K.slice_lift _)
    rw [he,K.cover.lift_mul,ia.1,ib.1,K.attach_mul]
    exact ⟨rfl,(Inn K.Ground).mul_mem ia.2 ib.2⟩

theorem onto {R : Graph K.Ground} (hr : R ∈ Inn K.Ground) :
    ∃ F, K.cover.lift F ∈ Inn K.Twist ∧ K.attach F = R := by
  induction hr using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨g,h,rfl⟩ := h
    obtain ⟨u,rfl⟩ := K.erase_surjective g
    obtain ⟨v,rfl⟩ := K.erase_surjective h
    refine ⟨_,?_,K.attach_atom u v⟩
    rw [K.lift_atom]
    exact Submonoid.subset_closure ⟨_,_,rfl⟩
  | one =>
    refine ⟨1,?_,K.attach_one⟩
    rw [K.cover.lift_one]
    exact (Inn K.Twist).one_mem
  | mul A B _ _ ia ib =>
    obtain ⟨P,hP,rfl⟩ := ia
    obtain ⟨Q,hQ,rfl⟩ := ib
    exact ⟨P*Q,by rw [K.cover.lift_mul]; exact (Inn K.Twist).mul_mem hP hQ,K.attach_mul P Q⟩

theorem transfer (F : Graph T) :
    K.cover.lift F ∈ Inn K.Twist ↔ K.attach F ∈ Inn K.Ground := by
  constructor
  · intro h
    have he := (K.across h).2
    rwa [K.slice_lift] at he
  · intro h
    obtain ⟨G,hG,he⟩ := K.onto h
    rwa [← K.attach_injective he]

noncomputable def compression : ↥(Inn K.Twist) ≃* ↥(Inn K.Ground) where
  toEquiv := Equiv.ofBijective
    (fun R => ⟨K.attach (K.slice R.val),(K.across R.property).2⟩) (by
      constructor
      · intro A B h
        have e := K.attach_injective (congrArg Subtype.val h)
        exact Subtype.ext ((K.across A.property).1.symm.trans
          ((congrArg K.cover.lift e).trans (K.across B.property).1))
      · rintro ⟨R,hr⟩
        obtain ⟨F,hF,rfl⟩ := K.onto hr
        refine ⟨⟨K.cover.lift F,hF⟩,Subtype.ext ?_⟩
        exact congrArg K.attach (K.slice_lift F))
  map_mul' A B := by
    apply Subtype.ext
    change K.attach (K.slice (A.val * B.val)) = K.attach (K.slice A.val) * K.attach (K.slice B.val)
    rw [← K.attach_mul]
    have ht := K.cover.lift_mul (K.slice A.val) (K.slice B.val)
    rw [(K.across A.property).1,(K.across B.property).1] at ht
    exact congrArg K.attach ((congrArg K.slice ht.symm).trans (K.slice_lift _))

theorem finite_test [Finite T] (F : Graph T) :
    K.cover.lift F ∈ Inn K.Twist ↔ fits (K.attach F) :=
  (K.transfer F).trans (first_order _)

end DiagramInner.Count
