import CavBase
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation

/-! Rank two. `Fin 4` is read as `𝔽₄` in bits, so `2 = u`, `3 = u²` and addition is XOR.
Row `r` omits the column `u r`; white is `r + c` and black is `u r + u² c`. -/
namespace BinaryTrade

/-- Multiplication by `u`. -/
private abbrev mu : Fin 4 → Fin 4 := ![0, 2, 3, 1]

private abbrev D2 (i j : Fin 4) : Prop := j ≠ mu i

private abbrev w2 (i j : Fin 4) : Fin 4 := i ^^^ j

private abbrev b2 (i j : Fin 4) : Fin 4 := mu i ^^^ mu (mu j)

/-- The bit coordinates of an element. -/
private abbrev e2 : Fin 4 → (Fin 2 → ZMod 2) := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]

private theorem mu_inj : Function.Injective mu := fun a b => by revert a b; decide

private theorem e2_inj : Function.Injective e2 := fun a b => by revert a b; decide

private theorem e2_add : ∀ i j : Fin 4, e2 i + e2 j = e2 (i ^^^ j) := by decide

private theorem row2 : ∀ r : Fin 4, ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    (∀ x, D2 r x ↔ x = i ∨ x = j ∨ x = k) ∧
    b2 r i = w2 r j ∧ b2 r j = w2 r k ∧ b2 r k = w2 r i := by decide

private theorem col2 : ∀ c : Fin 4, ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    (∀ x, D2 x c ↔ x = i ∨ x = j ∨ x = k) ∧
    b2 i c = w2 j c ∧ b2 j c = w2 k c ∧ b2 k c = w2 i c := by decide

private theorem sym2 : ∀ x r : Fin 4, (∃ c, D2 r c ∧ w2 r c = x) ↔ D2 x r := by decide

private theorem forced2 : ∀ r c t : Fin 4, (D2 r c ∧ (∃ j, D2 r j ∧ w2 r j = t) ∧
    (∃ i, D2 i c ∧ w2 i c = t) ∧ t ≠ w2 r c) → t = b2 r c := by decide

private theorem share2 : ∀ i j : Fin 4, ∃ c, D2 i c ∧ D2 j c := by decide

theorem rank_two : ∃ (D : Fin 4 → Fin 4 → Prop) (w b : Fin 4 → Fin 4 → Fin 4),
    Layout (fun _ => True) D w b ∧ ∀ f, f = w ∨ f = b →
      ∃ r c s : Fin 4 → (Fin 2 → ZMod 2), Function.Injective r ∧ Function.Injective c ∧
        Function.Injective s ∧ ∀ i j, D i j → r i + c j = s (f i j) := by
  refine ⟨D2, w2, b2, ⟨fun _ _ _ => ⟨trivial, trivial⟩, fun r _ => row2 r, fun c _ => col2 c,
    sym2, fun r c t h1 h2 h3 h4 => forced2 r c t ⟨h1, h2, h3, h4⟩, fun Q h r t _ _ => ?_⟩, ?_⟩
  · obtain ⟨c, hr, ht⟩ := share2 r t
    exact h r t c hr ht
  · rintro f (rfl | rfl)
    · exact ⟨e2, e2, e2, e2_inj, e2_inj, e2_inj, fun i j _ => e2_add i j⟩
    · exact ⟨e2 ∘ mu, e2 ∘ mu ∘ mu, e2, e2_inj.comp mu_inj, e2_inj.comp (mu_inj.comp mu_inj),
        e2_inj, fun i j _ => e2_add (mu i) (mu (mu j))⟩

end BinaryTrade

#print axioms BinaryTrade.rank_two
