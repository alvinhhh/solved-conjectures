import InnerDefs

/-!
# Half-diagrams in a regular involution monoid

A restriction on one side is a right ideal together with a left
multiplier having a specified left inverse on that ideal.
-/

namespace DiagramInner

open InnerMatrix

class Reflect (S : Type) [Monoid S] where
  rev : S → S
  twice : ∀ x, rev (rev x) = x
  turn : ∀ x y, rev (x * y) = rev y * rev x
  regular : ∀ x, x * rev x * x = x

export Reflect (rev twice turn regular)

structure Wing (S : Type) [Monoid S] where
  dom : S → Prop
  go : S
  back : S
  ideal : ∀ a b, dom a → dom (a*b)
  undo : ∀ a, dom a → back * (go * a) = a

structure Panel (S : Type) [Monoid S] where
  top : Wing S
  bot : Wing S

variable {S : Type} [Monoid S]

namespace Wing

def full : Wing S :=
  ⟨fun _ => True, 1, 1, fun _ _ _ => trivial, fun a _ => by simp⟩

def next (A B : Wing S) : Wing S where
  dom x := A.dom x ∧ B.dom (A.go * x)
  go := B.go * A.go
  back := A.back * B.back
  ideal _ _ h := ⟨A.ideal _ _ h.1, by rw [← mul_assoc]; exact B.ideal _ _ h.2⟩
  undo a h := by
    rw [mul_assoc, mul_assoc B.go, B.undo _ h.2, A.undo _ h.1]

variable [Reflect S]

theorem by_projection (A : Wing S) (x : S) : A.dom (x * rev x) ↔ A.dom x := by
  refine ⟨fun h => ?_, A.ideal _ _⟩
  have ha := A.ideal _ x h
  rwa [regular] at ha

end Wing

variable [Reflect S]

theorem rev_one : rev (1 : S) = 1 := by
  simpa only [one_mul, mul_one] using regular (1 : S)

theorem frame_eq {x y : S} (u v : S) (hy : y = u * x) (hx : x = v * y) :
    rev y * y = rev x * x := by
  have ha : y * (rev x * x) = y := by
    rw [hy, mul_assoc, ← mul_assoc x, regular]
  have hb : x * (rev y * y) = x := by
    rw [hx, mul_assoc, ← mul_assoc y, regular]
  have ht := congrArg rev hb
  rw [turn, turn, twice] at ht
  calc
    rev y * y = rev y * (y * (rev x * x)) := congrArg (rev y * ·) ha.symm
    _ = rev x * x := by rw [← mul_assoc, ← mul_assoc, ht]

theorem Wing.frame (A : Wing S) {x : S} (h : A.dom x) :
    rev (A.go * x) * (A.go * x) = rev x * x :=
  frame_eq A.go A.back rfl (A.undo x h).symm

namespace Panel

def full : Panel S := ⟨.full, .full⟩

def next (A B : Panel S) : Panel S := ⟨A.top.next B.top, A.bot.next B.bot⟩

def allowed (A : Panel S) (x : S) : Prop := A.top.dom x ∧ A.bot.dom (rev x)

def value (A : Panel S) (x : S) : S := A.top.go * x * rev A.bot.go

def graph (A : Panel S) : Graph S := ⟨fun x y => A.allowed x ∧ A.value x = y⟩

theorem graph_full : (full : Panel S).graph = 1 := by
  apply Graph.ext
  funext x y
  apply propext
  change ((True ∧ True) ∧ (1:S) * x * rev 1 = y) ↔ x = y
  simp [rev_one]

theorem allowed_next (A B : Panel S) (x : S) :
    (A.next B).allowed x ↔ A.allowed x ∧ B.allowed (A.value x) := by
  change ((A.top.dom x ∧ B.top.dom (A.top.go * x)) ∧
    A.bot.dom (rev x) ∧ B.bot.dom (A.bot.go * rev x)) ↔
    (A.top.dom x ∧ A.bot.dom (rev x)) ∧
    B.top.dom (A.top.go * x * rev A.bot.go) ∧ B.bot.dom (rev (A.top.go * x * rev A.bot.go))
  rw [turn, twice, turn, ← mul_assoc A.bot.go]
  constructor
  · rintro ⟨⟨ht,hu⟩,hb,hv⟩
    exact ⟨⟨ht,hb⟩, B.top.ideal _ _ hu, B.bot.ideal _ _ hv⟩
  · rintro ⟨⟨ht,hb⟩,hu,hv⟩
    have l := congrArg rev (A.top.undo x ht)
    have r := congrArg rev (A.bot.undo (rev x) hb)
    rw [turn, turn] at l
    rw [turn, turn, twice] at r
    have h₁ := B.top.ideal _ (rev A.bot.back) hu
    have h₂ := B.bot.ideal _ (rev A.top.back) hv
    rw [mul_assoc A.top.go, mul_assoc, r] at h₁
    rw [mul_assoc A.bot.go, mul_assoc, l] at h₂
    exact ⟨⟨ht,h₁⟩,hb,h₂⟩

theorem value_next (A B : Panel S) (x : S) :
    (A.next B).value x = B.value (A.value x) := by
  change B.top.go * A.top.go * x * rev (B.bot.go * A.bot.go) =
    B.top.go * (A.top.go * x * rev A.bot.go) * rev B.bot.go
  simp only [turn, mul_assoc]

theorem graph_next (A B : Panel S) :
    (A.next B).graph = A.graph * B.graph := by
  apply Graph.ext
  funext x z
  apply propext
  change ((A.next B).allowed x ∧ (A.next B).value x = z) ↔
    ∃ y, (A.allowed x ∧ A.value x = y) ∧ B.allowed y ∧ B.value y = z
  rw [allowed_next, value_next]
  constructor
  · rintro ⟨⟨ha,hb⟩,he⟩
    exact ⟨_,⟨ha,rfl⟩,hb,he⟩
  · rintro ⟨_,⟨ha,rfl⟩,hb,he⟩
    exact ⟨⟨ha,hb⟩,he⟩

end Panel
end DiagramInner
