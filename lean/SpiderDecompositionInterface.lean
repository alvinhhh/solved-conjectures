import SpiderArmsInterface
import SpiderFort

open SimpleGraph

namespace Spider

/-- The hull of the vertices of degree at least three. -/
def branchHull {V : Type} (T : SimpleGraph V) : Set V :=
  {x | ∀ B : Set V, (T.induce B).Connected →
    (∀ v, 3 ≤ Nat.card (T.neighborSet v) → v ∈ B) → x ∈ B}

/-- A labelled decomposition with the actual leaf at the end of each arm. -/
structure Decomposition {V : Type} (T : SimpleGraph V) where
  S : Set V
  hull : S = branchHull T
  connected : (T.induce S).Connected
  forced : ∀ B, Good T B → S ⊆ B
  A : S → Type
  finiteA : ∀ s, Finite (A s)
  d : ∀ s, A s → ℕ
  pos : ∀ s a, 0 < d s a
  iso : armGraph d (T.induce S) ≃g T
  stem_eq : ∀ s, iso (stemV d s) = s.val
  leaves : (Σ s, A s) ≃ {v // Nat.card (T.neighborSet v) = 1}
  tip_eq : ∀ s a, iso (armV d s a ⟨d s a - 1, Nat.sub_lt (pos s a) Nat.one_pos⟩) =
    (leaves ⟨s, a⟩).val

namespace Decomposition
variable {V : Type} {T : SimpleGraph V} (D : Decomposition T)

instance (s : D.S) : Finite (D.A s) := D.finiteA s

theorem containsStem {B : Set (ArmVertex D.d)}
    (h : Good (armGraph D.d (T.induce D.S)) B) : ContainsStem D.d B := by
  intro s
  apply D.iso.toEquiv.injective.mem_set_image.mp
  change D.iso (stemV D.d s) ∈ D.iso '' B
  rw [D.stem_eq]
  exact D.forced _ (h.map D.iso) s.property

theorem card_arms :
    Nat.card (Sigma D.A) = Nat.card {v // Nat.card (T.neighborSet v) = 1} :=
  Nat.card_congr D.leaves

end Decomposition
end Spider
