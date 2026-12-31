import ReesNormal

/-!
# Natural and zero-avoiding conjugacy on a Rees zero-matrix semigroup

An identity adjoined to the ambient semigroup can only give equality
in an intertwining equation. We keep that diagonal explicitly. For
nontrivial steps a single nonvanishing intertwining equation suffices.
-/

namespace ReesNormal

variable {I G J : Type} [Group G]

def Natural (p : J → I → Option G) (x y : Space I G J) : Prop :=
  x = y ∨ ∃ g h, mul p x g = mul p g y ∧ mul p y h = mul p h x ∧
    mul p (mul p h x) g = y ∧ mul p (mul p g y) h = x

def Survives (p : J → I → Option G) (x g : Space I G J) : Prop :=
  (x ≠ none → mul p x g ≠ none) ∧
    ∀ w, mul p w x ≠ none → mul p (mul p w x) g ≠ none

def Avoid (p : J → I → Option G) (x y : Space I G J) : Prop :=
  x = y ∨ ∃ g h, mul p x g = mul p g y ∧ mul p y h = mul p h x ∧
    Survives p x g ∧ Survives p y h

def Transfer (p : J → I → Option G) (x y : Space I G J) : Prop :=
  x = y ∨ ∃ i j l m a b s t c, x = some (i,a,l) ∧ y = some (j,b,m) ∧
    p l i = some s ∧ p m j = some t ∧ a*s*c = c*t*b

variable {p : J → I → Option G} {x y g h : Space I G J}

theorem times_zero (p : J → I → Option G) (x : Space I G J) :
    mul p x none = none := by cases x <;> rfl

theorem survive (e : mul p (mul p x g) h = x) : Survives p x g := by
  constructor
  · intro hx f
    rw [f] at e
    exact hx e.symm
  intro w hw f
  have a : mul p (mul p (mul p w x) g) h = mul p w x := by
    rw [assoc p w x g,assoc p w _ h,e]
  rw [f] at a
  exact hw a.symm

theorem Natural.avoid (e : Natural p x y) : Avoid p x y := by
  rcases e with h|⟨g,h,e,f,r,s⟩
  · exact Or.inl h
  exact Or.inr ⟨g,h,e,f,survive (by rw [e]; exact s),survive (by rw [f]; exact r)⟩

theorem transfer_of_intertwine (e : mul p x g = mul p g y)
    (nz : mul p x g ≠ none) : Transfer p x y := by
  rcases x with _|⟨i,a,l⟩
  · exact False.elim (nz rfl)
  rcases g with _|⟨k,c,r⟩
  · exact False.elim (nz rfl)
  rcases y with _|⟨j,b,m⟩
  · exact False.elim (nz e)
  cases s : p l k with
  | none => exact False.elim (nz (by simp [mul,s]))
  | some u =>
    cases t : p r j with
    | none => exact False.elim (nz (by rw [e]; simp [mul,t]))
    | some v =>
      simp only [mul,s,t,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,eq,rfl⟩ := e
      exact Or.inr ⟨_,_,_,_,a,b,u,v,c,rfl,rfl,s,t,eq⟩

theorem Avoid.transfer (e : Avoid p x y) : Transfer p x y := by
  rcases e with h|⟨g,h,e,f,r,s⟩
  · exact Or.inl h
  by_cases z : x = none
  · subst x
    have eq : y = none := by
      by_contra ne
      exact s.1 ne (f.trans (times_zero p _))
    exact Or.inl eq.symm
  exact transfer_of_intertwine e (r.1 z)

/-- A nonzero intertwiner has a reverse using both local inverses. -/
theorem Transfer.natural (e : Transfer p x y) : Natural p x y := by
  rcases e with h|⟨i,j,l,m,a,b,s,t,c,rfl,rfl,li,mj,eq⟩
  · exact Or.inl h
  have form : b = t⁻¹*(c⁻¹*(a*(s*c))) := by
    simpa only [mul_assoc,inv_mul_cancel_left] using
      congrArg (fun z => t⁻¹*(c⁻¹*z)) eq.symm
  refine Or.inr ⟨some (i,c,m),some (j,t⁻¹*c⁻¹*s⁻¹,l),?_,?_,?_,?_⟩
  · simp only [mul,li,mj,Option.map_some,eq]
  · simp [mul,li,mj,form,mul_assoc]
  · simp [mul,li,form,mul_assoc]
  simp [mul,mj,form,mul_assoc]

theorem natural_transfer : Natural p x y ↔ Transfer p x y :=
  ⟨fun h => h.avoid.transfer,Transfer.natural⟩

theorem avoid_natural : Avoid p x y ↔ Natural p x y :=
  ⟨fun h => h.transfer.natural,Natural.avoid⟩

end ReesNormal
