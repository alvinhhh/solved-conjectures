import DiagramWing

/-!
# The simultaneous centre in the two frame actions

A frame with source e is an element a satisfying a* a = e. Empty rectangles carry
no data. In a nonempty rectangle the only ambiguity is one common
right multiplier from the centre of the local group at e.
-/

namespace DiagramInner
open InnerMatrix

variable {S : Type} [Monoid S] [Reflect S]

def LocalUnit (e z : S) : Prop := rev z * z = e ∧ z * rev z = e

def Central (e z : S) : Prop :=
  LocalUnit e z ∧ ∀ k, LocalUnit e k → k * z = z * k

theorem right_support {x e : S} (hx : rev x * x = e) : x * e = x := by
  rw [← hx, ← mul_assoc, regular]

theorem left_support {x e : S} (hx : x * rev x = e) : e * x = x := by
  rw [← hx, regular]

theorem rev_support {x e : S} (hx : rev x * x = e) : e * rev x = rev x := by
  exact left_support (by rw [twice,hx])

private theorem extract {e a b c d : S}
    (hc : rev c * c = e) (hd : rev d * d = e) (h : a * rev b = c * rev d) :
    c = a * (rev b * d) := by
  rw [← mul_assoc, h, mul_assoc, hd, right_support hc]

private theorem exchange {e a b c d : S}
    (ha : rev a * a = e) (hb : rev b * b = e)
    (hc : rev c * c = e) (hd : rev d * d = e) (h : a * rev b = c * rev d) :
    rev a * c = rev b * d := by
  rw [extract hc hd h, ← mul_assoc, ha, ← mul_assoc, rev_support hb]

private theorem swap_eq {a b c d : S} (h : a * rev b = c * rev d) :
    b * rev a = d * rev c := by
  have hh := congrArg rev h
  simpa only [turn, twice] using hh

private theorem ratio {e a b c d : S}
    (ha : rev a * a = e) (hb : rev b * b = e)
    (hc : rev c * c = e) (hd : rev d * d = e) (h : a * rev b = c * rev d) :
    LocalUnit e (rev a * c) := by
  have u : c = a * (rev a * c) :=
    (extract hc hd h).trans (by rw [exchange ha hb hc hd h])
  have v : a = c * (rev c * a) :=
    (extract ha hb h.symm).trans (by rw [exchange hc hd ha hb h.symm])
  constructor
  · rw [turn, twice, mul_assoc, ← u, hc]
  · rw [turn, twice, mul_assoc, ← v, ha]

namespace Wing

def atFrame (W : Wing S) (e a : S) : Prop := rev a * a = e ∧ W.dom a

theorem atFrame.image {W : Wing S} {e a : S} (h : W.atFrame e a) :
    rev (W.go * a) * (W.go * a) = e := (W.frame h.2).trans h.1

theorem atFrame.act {W : Wing S} {e a k : S} (h : W.atFrame e a) (hk : LocalUnit e k) :
    W.atFrame e (a*k) := by
  refine ⟨?_,W.ideal _ _ h.2⟩
  rw [turn, mul_assoc, ← mul_assoc (rev a), h.1, left_support hk.2, hk.1]

def agrees (W V : Wing S) (e z : S) : Prop :=
  ∀ a, W.atFrame e a → V.go * a = W.go * a * z

theorem agrees.central {W V : Wing S} {e z a : S} (hm : W.agrees V e z)
    (hu : LocalUnit e z) (ha : W.atFrame e a) : Central e z := by
  refine ⟨hu,fun k hk => ?_⟩
  have t := hm (a*k) (ha.act hk)
  rw [← mul_assoc, hm a ha, ← mul_assoc W.go, mul_assoc (W.go * a) z k,
    mul_assoc (W.go * a) k z] at t
  have u := congrArg (rev (W.go * a) * ·) t
  rw [← mul_assoc _ _ (z*k), ha.image, ← mul_assoc _ _ (k*z), ha.image,
    ← mul_assoc e z, ← mul_assoc e k, left_support hu.2, left_support hk.2] at u
  exact u.symm

end Wing

namespace Panel

def rect (A : Panel S) (e a b : S) : Prop :=
  A.top.atFrame e a ∧ A.bot.atFrame e b

def live (A : Panel S) (e : S) : Prop := ∃ a b, A.rect e a b

def same (A B : Panel S) : Prop :=
  (∀ e a b, A.rect e a b ↔ B.rect e a b) ∧
  ∀ e, A.live e → ∃ z, Central e z ∧ A.top.agrees B.top e z ∧ A.bot.agrees B.bot e z

theorem allowed_pair (A : Panel S) {e a b : S}
    (ha : rev a * a = e) (hb : rev b * b = e) :
    A.allowed (a * rev b) ↔ A.rect e a b := by
  unfold allowed
  rw [turn, twice]
  constructor
  · rintro ⟨ht,hu⟩
    have t := A.top.ideal _ b ht
    have u := A.bot.ideal _ a hu
    rw [mul_assoc, hb, right_support ha] at t
    rw [mul_assoc, ha, right_support hb] at u
    exact ⟨⟨ha,t⟩,hb,u⟩
  · rintro ⟨ht,hu⟩
    exact ⟨A.top.ideal _ _ ht.2,A.bot.ideal _ _ hu.2⟩

theorem value_pair (A : Panel S) (a b : S) :
    A.value (a * rev b) = (A.top.go * a) * rev (A.bot.go * b) := by
  simp only [value, turn, mul_assoc]

private theorem include_rect {A B : Panel S} (h : A.graph = B.graph) {e a b : S}
    (hr : A.rect e a b) :
    B.rect e a b ∧ A.top.go * a * rev (A.bot.go * b) = B.top.go * a * rev (B.bot.go * b) := by
  have ht : A.graph.rel (a * rev b) (A.value (a * rev b)) :=
    ⟨(A.allowed_pair hr.1.1 hr.2.1).mpr hr,rfl⟩
  rw [h] at ht
  refine ⟨(B.allowed_pair hr.1.1 hr.2.1).mp ht.1,?_⟩
  rw [← value_pair, ← value_pair]
  exact ht.2.symm

theorem same_of_eq {A B : Panel S} (h : A.graph = B.graph) : A.same B := by
  refine ⟨fun _ _ _ => ⟨fun hr => (include_rect h hr).1,
    fun hr => (include_rect h.symm hr).1⟩,?_⟩
  rintro e ⟨a,b,ha,hb⟩
  obtain ⟨⟨ha',hb'⟩,he⟩ := include_rect h (show A.rect e a b from ⟨ha,hb⟩)
  let z := rev (A.top.go * a) * (B.top.go * a)
  have hz : LocalUnit e z := ratio ha.image hb.image ha'.image hb'.image he
  have hm : A.top.agrees B.top e z := by
    intro c hc
    obtain ⟨h',h₁⟩ := include_rect h (show A.rect e c b from ⟨hc,hb⟩)
    unfold z
    rw [exchange ha.image hb.image ha'.image hb'.image he]
    exact extract h'.1.image h'.2.image h₁
  have hn : A.bot.agrees B.bot e z := by
    intro d hd
    obtain ⟨h',h₁⟩ := include_rect h (show A.rect e a d from ⟨ha,hd⟩)
    exact extract h'.2.image h'.1.image (swap_eq h₁)
  exact ⟨z,hm.central hz ha,hm,hn⟩

private theorem matching_pair {A B : Panel S} (h : A.same B) {e a b : S}
    (hr : A.rect e a b) :
    B.allowed (a * rev b) ∧ B.value (a * rev b) = A.value (a * rev b) := by
  obtain ⟨z,hz,hu,hv⟩ := h.2 e ⟨a,b,hr⟩
  refine ⟨(B.allowed_pair hr.1.1 hr.2.1).mpr ((h.1 e a b).mp hr),?_⟩
  rw [value_pair, value_pair, hu a hr.1, hv b hr.2, turn,
    ← mul_assoc, mul_assoc (A.top.go * a), hz.1.2, right_support hr.1.image]

theorem eq_of_same {A B : Panel S} (h : A.same B) : A.graph = B.graph := by
  apply Graph.ext
  funext x y
  apply propext
  let e := rev x * x
  have he : rev e * e = e := by
    unfold e
    rw [turn,twice,mul_assoc,← mul_assoc x,regular]
  have hx : x * rev e = x := by
    unfold e
    rw [turn,twice,← mul_assoc,regular]
  have choose (W : Panel S) : W.allowed x ↔ W.rect e x e := by
    have t := W.allowed_pair (show rev x * x = e from rfl) he
    rwa [hx] at t
  have common : A.allowed x ↔ B.allowed x := (choose A).trans ((h.1 e x e).trans (choose B).symm)
  have val (ha : A.allowed x) : B.value x = A.value x := by
    have hv := (matching_pair h ((choose A).mp ha)).2
    rwa [hx] at hv
  change (A.allowed x ∧ A.value x = y) ↔ (B.allowed x ∧ B.value x = y)
  exact ⟨fun g => ⟨common.mp g.1,(val g.1).trans g.2⟩,
    fun g => ⟨common.mpr g.1,(val (common.mpr g.1)).symm.trans g.2⟩⟩

theorem kernel (A B : Panel S) : A.graph = B.graph ↔ A.same B :=
  ⟨same_of_eq, eq_of_same⟩

end Panel
end DiagramInner


/-!
# Counting closed components

The argument uses only nonnegativity and additivity up to a surcharge
depending on the two underlying shapes. This covers both the ordinary
and the loop-counting products.
-/

namespace DiagramInner
open InnerMatrix

structure Cover (M S : Type) [Monoid M] [Monoid S] where
  shape : M →* S
  depth : M → ℕ
  cost : S → S → ℕ
  depth_mul : ∀ a b, depth (a*b) = depth a + depth b + cost (shape a) (shape b)
  separates : ∀ {a b}, shape a = shape b → depth a = depth b → a = b
  change : ∀ (a : M) (s : S), ∃ b : M, shape b = s ∧ depth b = depth a

namespace Cover

variable {M S : Type} [Monoid M] [Monoid S]

def plain (S : Type) [Monoid S] : Cover S S where
  shape := MonoidHom.id S
  depth _ := 0
  cost _ _ := 0
  depth_mul _ _ := rfl
  separates h _ := h
  change _ s := ⟨s,rfl,rfl⟩

variable (C : Cover M S)

def lift (r : Graph S) : Graph M :=
  ⟨fun a b => r.rel (C.shape a) (C.shape b) ∧ C.depth a = C.depth b⟩

theorem lift_one : C.lift 1 = 1 := by
  apply Graph.ext
  funext a b
  apply propext
  change C.shape a = C.shape b ∧ C.depth a = C.depth b ↔ a = b
  exact ⟨fun h => C.separates h.1 h.2, fun e => e ▸ ⟨rfl, rfl⟩⟩

theorem lift_mul (r s : Graph S) : C.lift (r*s) = C.lift r * C.lift s := by
  apply Graph.ext
  funext a b
  apply propext
  change ((∃ x, r.rel (C.shape a) x ∧ s.rel x (C.shape b)) ∧ C.depth a = C.depth b) ↔
    ∃ v, (r.rel (C.shape a) (C.shape v) ∧ C.depth a = C.depth v) ∧
          s.rel (C.shape v) (C.shape b) ∧ C.depth v = C.depth b
  constructor
  · rintro ⟨⟨x,hx,hxb⟩,he⟩
    obtain ⟨v,hv,hd⟩ := C.change a x
    exact ⟨v,⟨by rwa [hv], hd.symm⟩,by rwa [hv],hd.trans he⟩
  · rintro ⟨v,⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨_,h₁,h₃⟩,h₂.trans h₄⟩

theorem lift_injective : Function.Injective C.lift := by
  intro r s h
  apply Graph.ext
  funext a b
  obtain ⟨x,rfl,_⟩ := C.change (1:M) a
  obtain ⟨y,rfl,hd⟩ := C.change x b
  have ht := congrArg (fun v : Graph M => v.rel x y) h
  change (r.rel (C.shape x) (C.shape y) ∧ C.depth x = C.depth y) =
    (s.rel (C.shape x) (C.shape y) ∧ C.depth x = C.depth y) at ht
  simpa only [hd, and_true] using ht

def upper (s : M) (x : S) : Prop :=
  C.shape s * x = x ∧ C.depth s + C.cost (C.shape s) x = 0

def lower (s : M) (x : S) : Prop :=
  x * C.shape s = x ∧ C.depth s + C.cost x (C.shape s) = 0

theorem upper_iff (s x : M) : C.upper s (C.shape x) ↔ s * x = x := by
  constructor
  · rintro ⟨he,hd⟩
    apply C.separates
    · rwa [map_mul]
    · rw [C.depth_mul]
      omega
  · intro he
    have hd := C.depth_mul s x
    rw [he] at hd
    exact ⟨by rw [← map_mul, he],by omega⟩

theorem lower_iff (s x : M) : C.lower s (C.shape x) ↔ x * s = x := by
  constructor
  · rintro ⟨he,hd⟩
    apply C.separates
    · rwa [map_mul]
    · rw [C.depth_mul]
      omega
  · intro he
    have hd := C.depth_mul x s
    rw [he] at hd
    exact ⟨by rw [← map_mul, he],by omega⟩

theorem upper_mul (s : M) (x y : S) (h : C.upper s x) : C.upper s (x*y) := by
  obtain ⟨a,rfl,_⟩ := C.change (1:M) x
  obtain ⟨b,rfl,_⟩ := C.change (1:M) y
  rw [← map_mul,upper_iff,← mul_assoc,(C.upper_iff s a).mp h]

theorem lower_mul (s : M) (x y : S) (h : C.lower s x) : C.lower s (y*x) := by
  obtain ⟨a,rfl,_⟩ := C.change (1:M) x
  obtain ⟨b,rfl,_⟩ := C.change (1:M) y
  rw [← map_mul,lower_iff,mul_assoc,(C.lower_iff s a).mp h]

theorem depth_fixed {g h x : M} (hu : g*h*x = x) (hl : x*(g*h) = x) :
    C.depth (h*x*g) = C.depth x := by
  have e : g * (h*x*g) * h = x := by
    rw [← mul_assoc g (h*x), ← mul_assoc g h, hu, mul_assoc, hl]
  have hd (u v : M) : C.depth u ≤ C.depth (u*v) ∧ C.depth v ≤ C.depth (u*v) := by
    rw [C.depth_mul]
    omega
  exact Nat.le_antisymm
    (((hd g (h*x*g)).2.trans (hd (g*(h*x*g)) h).1).trans_eq (congrArg C.depth e))
    ((hd h x).2.trans (hd (h*x) g).1)

variable [Reflect S]

def atom (g h : M) : Panel S where
  top := {
    dom := C.upper (g*h)
    go := C.shape h
    back := C.shape g
    ideal := C.upper_mul (g*h)
    undo := fun x hx => by rw [← mul_assoc, ← map_mul]; exact hx.1 }
  bot := {
    dom := fun x => C.lower (g*h) (rev x)
    go := rev (C.shape g)
    back := rev (C.shape h)
    ideal := fun a b ha => by rw [turn]; exact C.lower_mul _ _ _ ha
    undo := fun x hx => by
      have e := congrArg rev hx.1
      rw [turn,twice,map_mul,turn,mul_assoc] at e
      exact e }

theorem atom_allowed (g h x : M) :
    (C.atom g h).allowed (C.shape x) ↔ g*h*x = x ∧ x*(g*h) = x := by
  change C.upper (g*h) (C.shape x) ∧ C.lower (g*h) (rev (rev (C.shape x))) ↔ _
  rw [twice,upper_iff,lower_iff]

theorem atom_value (g h : M) (x : S) :
    (C.atom g h).value x = C.shape h * x * C.shape g := by
  change C.shape h * x * rev (rev (C.shape g)) = _
  rw [twice]

theorem lift_atom (g h : M) : C.lift (C.atom g h).graph = phi g h := by
  apply Graph.ext
  funext x y
  apply propext
  change (((C.atom g h).allowed (C.shape x) ∧
    (C.atom g h).value (C.shape x) = C.shape y) ∧ C.depth x = C.depth y) ↔
    g*h*x = x ∧ x*(g*h) = x ∧ h*x*g = y
  rw [atom_allowed, atom_value, ← map_mul, ← map_mul]
  constructor
  · rintro ⟨⟨⟨hu,hl⟩,hs⟩,hd⟩
    exact ⟨hu,hl,C.separates hs ((C.depth_fixed hu hl).trans hd)⟩
  · rintro ⟨hu,hl,rfl⟩
    exact ⟨⟨⟨hu,hl⟩,rfl⟩,(C.depth_fixed hu hl).symm⟩

end Cover
end DiagramInner
