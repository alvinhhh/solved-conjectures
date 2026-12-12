import WordRealBound
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

namespace WordsUpper
open Filter
variable {α : Type} {w : ℕ → α}

def exponents (w : ℕ → α) (n : ℕ) : Set ℝ :=
  {x | ∃ s p m, 0 < p ∧ n = p+m ∧ Match w s p m ∧ x = (n : ℝ)/p}

noncomputable def byLength (w : ℕ → α) (n : ℕ) := sSup (exponents w n)

theorem bounded_exponents (w : ℕ → α) (n : ℕ) : BddAbove (exponents w n) := by
  refine ⟨(n : ℝ),?_⟩
  rintro _ ⟨s,p,m,hp,_,_,rfl⟩
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ p from hp))

theorem ex_le {s p m : ℕ} (hp : 0 < p) (per : Match w s p m) :
    ((p+m : ℕ) : ℝ)/p ≤ byLength w (p+m) :=
  le_csSup (bounded_exponents w _) ⟨s,p,m,hp,rfl,per,rfl⟩

theorem eventual_bound {x : ℝ} (hx : x ∈ thresholds w) :
    ∀ᶠ n in atTop, byLength w n ≤ x := by
  obtain ⟨N,h⟩ := hx
  apply eventually_atTop.2
  refine ⟨N+1,fun n hn => ?_⟩
  have hne : (exponents w n).Nonempty :=
    ⟨_,0,n,0,by omega,rfl,by intro i hi; omega,rfl⟩
  apply csSup_le hne
  rintro _ ⟨s,p,m,hp,rfl,per,rfl⟩
  exact ((div_lt_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)).mpr
    (h s p m hp (by omega) per)).le

theorem threshold_of_eventual {x y : ℝ}
    (hx : ∀ᶠ n in atTop, byLength w n ≤ x) (hxy : x < y) : y ∈ thresholds w := by
  obtain ⟨N,h⟩ := eventually_atTop.1 hx
  refine ⟨N,fun s p m hp hn per => ?_⟩
  exact (div_lt_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)).mp
    (((ex_le hp per).trans (h _ hn)).trans_lt hxy)

theorem finite_iff : (thresholds w).Nonempty ↔
    ∃ x : ℝ, ∀ᶠ n in atTop, byLength w n ≤ x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,eventual_bound hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x+1,threshold_of_eventual hx (by linarith)⟩

theorem ace_eq_limsup (hw : (thresholds w).Nonempty) :
    ace w = limsup (byLength w) atTop := by
  rw [limsup_eq]
  let E := {x : ℝ | ∀ᶠ n in atTop, byLength w n ≤ x}
  have ne : E.Nonempty := finite_iff.mp hw
  have low (x : ℝ) (hx : x ∈ E) : ace w ≤ x := by
    by_contra! bad
    obtain ⟨y,hxy,hya⟩ := exists_between bad
    exact (not_le_of_gt hya) (csInf_le ⟨1,one_lower w⟩ (threshold_of_eventual hx hxy))
  apply le_antisymm (le_csInf ne low)
  apply le_csInf hw
  intro x hx
  exact csInf_le (show BddBelow E from ⟨ace w,fun x => low x⟩) (eventual_bound hx)

#print axioms finite_iff
#print axioms ace_eq_limsup
end WordsUpper
