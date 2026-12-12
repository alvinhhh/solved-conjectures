import DyadicModel
import Mathlib.Data.Fin.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace DyadicMeans

theorem choices_mono {m : ℕ} {a : Code m} (ha : StrictMono a)
    {g : ℕ → Fin (m+1)}
    (hg : ∀ i, nearest a i = (x i - a (g i))^2) : Monotone g := by
  intro i j hij
  rcases eq_or_lt_of_le hij with hij | hij
  · subst j
    exact le_rfl
  · by_contra hn
    have hindex : g j < g i := lt_of_not_ge hn
    have hcenter : a (g j) < a (g i) := ha hindex
    have hx : x i < x j := by
      dsimp [x]
      exact add_lt_add_left (Nat.cast_lt.mpr hij) 1
    have hi := nearest_le a i (g j)
    have hj := nearest_le a j (g i)
    rw [hg i] at hi
    rw [hg j] at hj
    have hprod : 0 < (x j - x i) * (a (g i) - a (g j)) :=
      mul_pos (sub_pos.mpr hx) (sub_pos.mpr hcenter)
    nlinarith

private theorem surjective_zero {m : ℕ} {g : ℕ → Fin (m+1)}
    (hg : Monotone g) (hon : Function.Surjective g) : (g 0).val = 0 := by
  obtain ⟨r, hr⟩ := hon (⟨0, Nat.zero_lt_succ m⟩ : Fin (m+1))
  have hle : g 0 ≤ g r := hg (Nat.zero_le r)
  rw [hr] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem surjective_step {m : ℕ} {g : ℕ → Fin (m+1)}
    (hg : Monotone g) (hon : Function.Surjective g) (i : ℕ) :
    (g (i+1)).val ≤ (g i).val + 1 := by
  by_contra hn
  have hgap : (g i).val + 1 < (g (i+1)).val := by omega
  let k : Fin (m+1) := ⟨(g i).val + 1, lt_trans hgap (g (i+1)).isLt⟩
  obtain ⟨r, hr⟩ := hon k
  by_cases hri : r ≤ i
  · have hmono : g r ≤ g i := hg hri
    rw [hr] at hmono
    have hv : k.val ≤ (g i).val := hmono
    change (g i).val + 1 ≤ (g i).val at hv
    omega
  · have hir : i+1 ≤ r := by omega
    have hmono : g (i+1) ≤ g r := hg hir
    rw [hr] at hmono
    have hv : (g (i+1)).val ≤ k.val := hmono
    change (g (i+1)).val ≤ (g i).val + 1 at hv
    omega

private theorem initial_values {m : ℕ} {g : ℕ → Fin (m+1)}
    (hg : Monotone g) (hon : Function.Surjective g)
    (hdiff : ∀ i : ℕ, i+2 < m → g i ≠ g (i+1)) :
    ∀ t : ℕ, t+1 < m → (g t).val = t := by
  intro t
  induction t with
  | zero =>
      intro _
      exact surjective_zero hg hon
  | succ t ih =>
      intro ht
      have ht' : t+1 < m := by omega
      have heq : (g t).val = t := ih ht'
      have hstep := surjective_step hg hon t
      have hle : (g t).val ≤ (g (t+1)).val := hg (Nat.le_succ t)
      have hne : (g t).val ≠ (g (t+1)).val := by
        intro hval
        apply hdiff t (by omega)
        exact Fin.ext hval
      have hnext : (g (t+1)).val = t+1 := by omega
      exact hnext

theorem singleton {m : ℕ} {g : ℕ → Fin (m+1)}
    (hg : Monotone g) (hon : Function.Surjective g)
    (hdiff : ∀ i : ℕ, i+2 < m → g i ≠ g (i+1))
    (j : Fin (m+1)) (hj : j.val+2 < m) :
    ∀ i : ℕ, g i = j ↔ i = j.val := by
  intro i
  constructor
  · intro hi
    have hbefore : i ≤ j.val := by
      by_contra hn
      have hji : j.val+1 ≤ i := by omega
      have hmono : (g (j.val+1)).val ≤ (g i).val := hg hji
      have hfix : (g (j.val+1)).val = j.val+1 :=
        initial_values hg hon hdiff (j.val+1) (by omega)
      have hvalue : (g i).val = j.val := congrArg Fin.val hi
      omega
    have hfix : (g i).val = i := initial_values hg hon hdiff i (by omega)
    have hvalue : (g i).val = j.val := congrArg Fin.val hi
    omega
  · intro hi
    subst i
    apply Fin.ext
    exact initial_values hg hon hdiff j.val (by omega)

#print axioms choices_mono
#print axioms singleton

end DyadicMeans
