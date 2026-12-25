import IsoCliqueBuild

/-!
# Minimum graph order for a prescribed clique isolation sequence

For a nonincreasing list of natural numbers, the least graph order realizing
the list is its sum. The conclusion holds both for a prescribed prefix and
for the full sequence extended by zeros. Indices start at zero, so entry
`a i` prescribes the isolation number for cliques of size `i + 1`.
-/

namespace CliqueIsolation

open Finset

/-- Minimum order for the specified first `k` clique isolation numbers. -/
theorem minimum_order (k : ℕ) (a : ℕ → ℕ) (ha : AntitoneOn a ↑(range k)) :
    IsLeast {n : ℕ | ∃ (α : Type) (E : α → α → Prop) (V : Finset α),
      Std.Symm E ∧ Std.Irrefl E ∧ V.card = n ∧
      ∀ i < k, IsNumber E V (i + 1) (a i)} (∑ i ∈ range k, a i) := by
  obtain ⟨E, V, hs, hir, hv, h, _⟩ := construct k a ha
  refine ⟨⟨ℕ × ℕ, E, V, hs, hir, hv, h⟩, ?_⟩
  rintro _ ⟨α, F, W, _, _, rfl, hW⟩
  exact sum_le_card F W k a hW

/-- Minimum order when every subsequent clique isolation number must be zero. -/
theorem minimum_order_exact (k : ℕ) (a : ℕ → ℕ) (ha : AntitoneOn a ↑(range k)) :
    IsLeast {n : ℕ | ∃ (α : Type) (E : α → α → Prop) (V : Finset α),
      Std.Symm E ∧ Std.Irrefl E ∧ V.card = n ∧
      (∀ i < k, IsNumber E V (i + 1) (a i)) ∧
      (∀ i ≥ k, IsNumber E V (i + 1) 0)} (∑ i ∈ range k, a i) := by
  obtain ⟨E, V, hs, hir, hv, h⟩ := construct k a ha
  refine ⟨⟨ℕ × ℕ, E, V, hs, hir, hv, h⟩, ?_⟩
  rintro _ ⟨α, F, W, _, _, rfl, hW, _⟩
  exact sum_le_card F W k a hW

end CliqueIsolation

#print axioms CliqueIsolation.minimum_order
#print axioms CliqueIsolation.minimum_order_exact
