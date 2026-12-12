import BKKP

/-! The isotope formulation of Problem 7.5, directly from the definitions. -/
namespace BKKP

def Bij {α β : Type} (f : β → α) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ ∀ a, ∃ x, f x = a

def Isotope {α β : Type} (m : α → α → α) (p : β → β → β) (i : β) : Prop :=
  (∀ x, p i x = x ∧ p x i = x) ∧
  ∃ f g h : β → α, Bij f ∧ Bij g ∧ Bij h ∧ ∀ x y, h (p x y) = m (f x) (g y)

def Universal {α : Type} (m : α → α → α)
    (P : ∀ β : Type, (β → β → β) → β → Prop) : Prop :=
  ∀ (β : Type) (p : β → β → β) (i : β), Isotope m p i → P β p i

def Flex (β : Type) (p : β → β → β) (_ : β) : Prop :=
  ∀ x y, p x (p y x) = p (p x y) x

def AAIP (β : Type) (p : β → β → β) (i : β) : Prop :=
  ∃ j : β → β, (∀ x, p x (j x) = i ∧ p (j x) x = i) ∧
    ∀ x y, j (p x y) = p (j y) (j x)

variable {α : Type} {e : α} {m d : α → α → α}

structure LoopLaws (e : α) (m d : α → α → α) : Prop where
  neutral : ∀ x, m e x = x ∧ m x e = x
  divide : ∀ x y, m x (d x y) = y ∧ d x (m x y) = y ∧
    m (d x y) x = y ∧ d x (m y x) = y

/-- In the commutative case, d represents both divisions. The two maps on the
inputs are recovered from the output map and the identity of the isotope. -/
theorem all_flexible (l : LoopLaws e m d) (hf : UFlex m d) : Universal m Flex := by
  rintro β p i ⟨hi, f, g, h, _, _, hh, eq⟩ x y
  have hf' (a : β) : f a = d (g i) (h a) := by
    have h₁ := eq a i
    rw [(hi a).2] at h₁
    rw [h₁, (l.divide _ _).2.2.2]
  have hg' (a : β) : g a = d (f i) (h a) := by
    have h₁ := eq i a
    rw [(hi a).1] at h₁
    rw [h₁, (l.divide _ _).2.1]
  have tr (a b : β) : h (p a b) = m (d (g i) (h a)) (d (f i) (h b)) :=
    by rw [eq a b, hf' a, hg' b]
  apply hh.1
  rw [tr, tr, tr, tr]
  exact hf (g i) (f i) (h x) (h y)

/-- The isotope r ⋆ s = r · (x ∖ s) has identity x. Applying its inverse
law to y and x · z forces the middle Bol identity in the original loop. -/
theorem universal_aaip_implies_middle (l : LoopLaws e m d)
    (hu : Universal m AAIP) : MiddleBol m d := by
  intro x y z
  let p := fun r s => m r (d x s)
  have hii : Bij (fun t : α => t) := ⟨fun _ _ he => he, fun t => ⟨t, rfl⟩⟩
  have hx : Bij (d x) := by
    constructor
    · intro a b hab
      have he := congrArg (m x) hab
      rwa [(l.divide _ _).1, (l.divide _ _).1] at he
    · exact fun a => ⟨m x a, (l.divide _ _).2.1⟩
  have he : d x x = e := by
    have h := (l.divide x e).2.1
    rwa [(l.neutral x).2] at h
  have iso : Isotope m p x :=
    ⟨fun t => ⟨(l.divide _ _).1, by unfold p; rw [he, (l.neutral _).2]⟩,
      (fun a => a), d x, (fun a => a), hii, hx, hii, fun _ _ => rfl⟩
  obtain ⟨j, hj, hm⟩ := hu α p x iso
  have right (a : α) : d x (j a) = d a x := by
    have h : m a (d x (j a)) = x := (hj a).1
    exact (l.divide a (d x (j a))).2.1.symm.trans (congrArg (d a) h)
  have left : j (m x z) = d z x := by
    have h : m (j (m x z)) (d x (m x z)) = x := (hj (m x z)).2
    rw [(l.divide x z).2.1] at h
    exact (l.divide z (j (m x z))).2.2.2.symm.trans (congrArg (d z) h)
  have h := hm y (m x z)
  unfold p at h
  rw [(l.divide x z).2.1, left, right] at h
  rw [← right, (l.divide _ _).1, h]

/-- Three input bits, three independent pairs of bits, and the central bit. -/
abbrev Bits := Bool × Bool × Bool × P × P × P × Bool

def encode (x : L) : Bits :=
  (x.a.1.1, x.a.1.2, x.b.1.2, x.a.2, x.b.2, x.c.2, x.t)

def decode : Bits → L
  | (a,b,c,u,v,w,t) => ⟨((a,b),u),((a,c),v),((a,b ^^ c),w),t,⟨rfl,rfl,rfl⟩⟩

theorem ten_bits : Bij encode := by
  have inv (x : L) : decode (encode x) = x := by
    rcases x with ⟨⟨⟨a,b⟩,u⟩,⟨⟨a',c⟩,v⟩,⟨⟨a'',e⟩,w⟩,t,h⟩
    change a = a' ∧ a = a'' ∧ (b ^^ c) = e at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  constructor
  · intro x y h
    exact (inv x).symm.trans ((congrArg decode h).trans (inv y))
  · rintro ⟨a,b,c,u,v,w,t⟩
    exact ⟨decode (a,b,c,u,v,w,t), rfl⟩

#print axioms BKKP.ten_bits

theorem problem75_all : ∃ (α : Type) (e : α) (m d : α → α → α),
    LoopLaws e m d ∧ (∀ x y, m x y = m y x) ∧ Universal m Flex ∧
    AAIP α m e ∧ ¬ MiddleBol m d ∧ ¬ Universal m AAIP := by
  obtain ⟨α, e, m, d, j, u, q, c, f, k, a, h⟩ := problem75
  have l : LoopLaws e m d := ⟨u, q⟩
  exact ⟨α, e, m, d, l, c, all_flexible l f, ⟨j, k, a⟩, h,
    fun hu => h (universal_aaip_implies_middle l hu)⟩

#print axioms BKKP.problem75_all
end BKKP
