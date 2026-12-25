import FoldSeparate

/-! Suffix summation permutes the bounded words. -/
namespace FoldGap

def entry {d : Nat} (w : Word d) (i : Nat) : Nat :=
  if h : i < d then w ⟨i,h⟩ else 0

def suffixes {d : Nat} (r : Word d) : Word d :=
  fun j => strip r j.val % (2*d)

def differences {d : Nat} (w : Word d) : Word d :=
  fun j => (w j + 2*d - entry w (j.val+1)) % (2*d)

theorem suffixes_small {d : Nat} (r : Word d) : small (suffixes r) := by
  intro j
  have hj := j.isLt
  exact Nat.mod_lt (strip r j.val) (show 0 < 2*d by omega)

theorem differences_small {d : Nat} (w : Word d) : small (differences w) := by
  intro j
  have hj := j.isLt
  unfold differences
  exact Nat.mod_lt _ (show 0 < 2*d by omega)

theorem entry_suffixes {d : Nat} (r : Word d) (i : Nat) :
    entry (suffixes r) i = strip r i % (2*d) := by
  unfold entry
  split
  · rfl
  · rename_i h
    rw [strip_end _ (Nat.le_of_not_lt h), Nat.zero_mod]

theorem cancel_difference {x y m : Nat} (hx : x < m) (hy : y < m) :
    ((x+y) % m + m - y) % m = x := by
  by_cases h : x+y < m
  · rw [Nat.mod_eq_of_lt h, show x+y+m-y = x+m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hx]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h),
        Nat.mod_eq_of_lt (show x+y-m < m by omega),
        show x+y-m+m-y = x by omega, Nat.mod_eq_of_lt hx]

theorem differences_suffixes {d : Nat} {r : Word d} (hr : small r) :
    differences (suffixes r) = r := by
  funext j
  unfold differences
  rw [entry_suffixes]
  unfold suffixes
  rw [strip_next r j.isLt, ← Nat.add_mod_mod (r j) (strip r (j.val+1)) (2*d)]
  have hj := j.isLt
  exact cancel_difference (hr j) (Nat.mod_lt _ (show 0 < 2*d by omega))

theorem suffixes_differences_at {d : Nat} {w : Word d} (hw : small w) (i : Nat) :
    strip (differences w) i % (2*d) = entry w i := by
  by_cases hi : i < d
  · have hy : entry w (i+1) < 2*d := by
      unfold entry
      split
      · exact hw _
      · omega
    rw [strip_next _ hi, ← Nat.add_mod_mod, suffixes_differences_at hw (i+1)]
    unfold differences
    have hle : entry w (i+1) ≤ w ⟨i,hi⟩ + 2*d := by omega
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hle, Nat.add_mod_right,
        Nat.mod_eq_of_lt (hw ⟨i,hi⟩)]
    rw [entry, dite_eq_left hi]
  · rw [strip_end _ (Nat.le_of_not_lt hi), Nat.zero_mod, entry, dite_eq_right hi]
termination_by d-i

theorem suffixes_differences {d : Nat} {w : Word d} (hw : small w) :
    suffixes (differences w) = w := by
  funext j
  unfold suffixes
  rw [suffixes_differences_at hw, entry, dite_eq_left j.isLt]

theorem good_suffixes {d : Nat} (r : Word d) :
    good r ↔ ∀ j, suffixes r j = 0 ∨ d ≤ suffixes r j := by
  exact ⟨fun h j => h j.val j.isLt, fun h i hi => h ⟨i,hi⟩⟩

end FoldGap
