import RowsBasic

namespace TernaryRows

def Equivalent (v w : Word) : Prop :=
  (∀ x : Letter, v.count x = w.count x) ∧
    ∀ x y : Letter, pairs x y v = pairs x y w

def Least (w : Word) : Prop :=
  ∀ v : Word, Equivalent v w → ¬ Earlier v w

private theorem pair_sum {x y : Letter} (h : x ≠ y) (v : Word) :
    pairs x y v + pairs y x v = v.count x * v.count y := by
  induction v with
  | nil => simp [pairs]
  | cons c v ih =>
    rw [pairs, pairs, List.count_cons, List.count_cons]
    by_cases hx : c = x
    · subst c
      simp [h, Nat.add_mul]
      omega
    by_cases hy : c = y
    · subst c
      simp [hx, Nat.mul_add]
      omega
    · simpa [hx, hy] using ih

private theorem pair_self (x : Letter) (v : Word) :
    2 * pairs x x v + v.count x = v.count x * v.count x := by
  induction v with
  | nil => simp [pairs]
  | cons c v ih =>
    rw [pairs, List.count_cons]
    by_cases h : c = x
    · subst c
      simp [Nat.add_mul, Nat.mul_add]
      omega
    · simpa [h] using ih

private theorem letters (x : Letter) : x = C ∨ x = B ∨ x = A := by
  revert x
  decide

theorem same_iff (v w : Word) : Same v w ↔ Equivalent v w := by
  constructor
  · rintro ⟨ha, hb, hc, hca, hcb, hba⟩
    have counts (x : Letter) : v.count x = w.count x := by
      rcases letters x with rfl | rfl | rfl <;> assumption
    have diag (x : Letter) : pairs x x v = pairs x x w := by
      have hv := pair_self x v
      rw [counts x] at hv
      have hw := pair_self x w
      omega
    have rev {x y : Letter} (hne : x ≠ y) (hxy : pairs x y v = pairs x y w) :
        pairs y x v = pairs y x w := by
      have hv := pair_sum hne v
      rw [counts x, counts y, hxy] at hv
      have hw := pair_sum hne w
      omega
    have hac := rev (by decide) hca
    have hbc := rev (by decide) hcb
    have hab := rev (by decide) hba
    refine ⟨counts, ?_⟩
    intro x y
    rcases letters x with rfl | rfl | rfl <;>
      rcases letters y with rfl | rfl | rfl <;> first | exact diag _ | assumption
  · rintro ⟨h, p⟩
    exact ⟨h A, h B, h C, p C A, p C B, p B A⟩

theorem least_iff (w : Word) : Least w ↔ ¬ Reject w := by
  constructor
  · rintro h ⟨v, hv, he⟩
    exact h v ((same_iff v w).mp hv) he
  · intro h v hv he
    exact h ⟨v, (same_iff v w).mpr hv, he⟩

end TernaryRows
