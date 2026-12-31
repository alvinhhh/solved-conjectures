import PrimaryClosure

/-! Coordinates for transformations of a three-element set. -/

namespace PrimaryTrans

inductive Tri
  | a | b | c
  deriving DecidableEq

def tab (x y z : Tri) : Tri → Tri
  | .a => x
  | .b => y
  | .c => z

structure Reindex (X Y : Type) where
  toFun : X → Y
  invFun : Y → X
  left : ∀ x, invFun (toFun x) = x
  right : ∀ y, toFun (invFun y) = y

theorem tab_eta (f : Tri → Tri) : tab (f .a) (f .b) (f .c) = f := by
  funext i
  cases i <;> rfl

end PrimaryTrans
