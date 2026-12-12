import SchreierCoeffs
import SchreierLiteral

/-! The fixed right-hand side in the printed question and the finite shift formulas. -/
namespace SchreierCount

/-- After reducing p/q to u/v, each sequence is a fixed integer combination of the
other at shifts 0 through u+v-1. The last two equalities specify the combinations
by finite differences. A right-hand side independent of n cannot work. -/
theorem answer {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (¬ ∃ z : ℤ, ∀ n : ℕ, 0 < n → maximal p q n = z) ∧
    ∃ g u v a b : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧
      p = g*u ∧ q = g*v ∧ Nat.Coprime u v ∧
      0 < b ∧ b ≤ v ∧ u*b = v*a + 1 ∧
      Combination (u+v-1) (ordinary p q) (maximal p q) ∧
      Combination (u+v-1) (maximal p q) (ordinary p q) ∧
      ∀ n : ℕ, 0 < n →
        maximal p q n = ordinary p q n - diff b (ordinary p q) (n+a) ∧
        ordinary p q n = recover u v (maximal p q) n := by
  refine ⟨not_constant hp hq, ?_⟩
  obtain ⟨g, u, v, hg, hu, hv, rfl, rfl, hc⟩ := normalize hp hq
  obtain ⟨a, b, hb, hle, he⟩ := parameters hu hv hc
  refine ⟨g, u, v, a, b, hg, hu, hv, rfl, rfl, hc, hb, hle, he, ?_⟩
  obtain ⟨hs, hm⟩ := scale (p := u) (q := v) hg
  rw [hs, hm]
  exact ⟨forward_coeffs hu hv hle he, reverse_coeffs hu hv hc,
    fun _ hn => ⟨one_step hu hv hn he, inverse hu hv hc hn⟩⟩

end SchreierCount
