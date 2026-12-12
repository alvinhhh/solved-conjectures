import WordBridges
import WordDefs

/-! Fractional powers and ACE, arXiv:2506.04091v2, §1.1, p. 3. -/
namespace WordSupremum
open WordsUpper Filter
noncomputable section
variable {α β : Type} {w : ℕ → α} {s n p m : ℕ}

/-- The finite word u is a prefix of the infinite repetition of the nonempty root y. -/
def Power (u y : List α) : Prop :=
  0 < y.length ∧ ∀ i < u.length, u[i]? = y[i % y.length]?

def powers (u : List α) : Set ℝ :=
  {x | ∃ y, Power u y ∧ x = (u.length : ℝ) / y.length}

def E (u : List α) := sSup (powers u)

def factorValues (w : ℕ → α) (n : ℕ) : Set ℝ :=
  Set.range (fun s => E (block w s n))

def maxE (w : ℕ → α) (n : ℕ) := sSup (factorValues w n)
def ACE (w : ℕ → α) := limsup (maxE w) atTop
def FiniteACE (w : ℕ → α) : Prop := ∃ x : ℝ, ∀ᶠ n in atTop, maxE w n ≤ x

theorem read_block (hi : i < n) : (block w s n)[i]? = some (w (s+i)) := by
  rw [List.getElem?_eq_getElem (by simpa using hi), bget]

theorem power_of_match (hp : 0 < p) (h : Match w s p m) :
    Power (block w s (p+m)) (block w s p) := by
  refine ⟨by simpa, ?_⟩
  intro i hi
  rw [blen] at hi
  rw [blen, read_block hi, read_block (Nat.mod_lt i hp)]
  congr 1
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < p
    · rw [Nat.mod_eq_of_lt hlt]
    have he := h (i-p) (by omega)
    rw [show s+p+(i-p) = s+i by omega] at he
    rw [← he, Nat.mod_eq_sub_mod (le_of_not_gt hlt)]
    exact ih (i-p) (by omega) (by omega)

theorem match_of_power {y : List α} (h : Power (block w s (p+m)) y)
    (len : y.length = p) : Match w s p m := by
  intro i hi
  have h₁ := h.2 i (by rw [blen]; omega)
  have h₂ := h.2 (p+i) (by rw [blen]; omega)
  rw [len, read_block (by omega)] at h₁
  rw [len, read_block (by omega), Nat.add_mod_left, ← Nat.add_assoc] at h₂
  exact Option.some.inj (h₁.trans h₂.symm)

theorem power_iff_match :
    (∃ y, y.length = p ∧ Power (block w s (p+m)) y) ↔ 0 < p ∧ Match w s p m := by
  constructor
  · rintro ⟨y,hl,hy⟩
    exact ⟨hl ▸ hy.1,match_of_power hy hl⟩
  · rintro ⟨hp,h⟩
    exact ⟨_,blen _ _ _,power_of_match hp h⟩

theorem powers_bounded (u : List α) : BddAbove (powers u) := by
  refine ⟨(u.length : ℝ),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ y.length from hy.1))

theorem period_le_E (hp : 0 < p) (h : Match w s p m) :
    ((p+m : ℕ) : ℝ)/p ≤ E (block w s (p+m)) :=
  le_csSup (powers_bounded _) ⟨_,power_of_match hp h,by rw [blen,blen]⟩

theorem E_le_byLength (w : ℕ → α) (s : ℕ) (hn : 0 < n) :
    E (block w s n) ≤ byLength w n := by
  have trivialPeriod : Match w s n 0 := by intro i hi; omega
  have unit : (1 : ℝ) ≤ byLength w n := by
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [Nat.add_zero, div_self pos.ne'] using ex_le hn trivialPeriod
  unfold E
  refine csSup_le ?_ ?_
  · exact ⟨_,_,power_of_match hn trivialPeriod,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [blen]
  by_cases h : y.length ≤ n
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm] at hy ⊢
    exact ex_le hy.1 (match_of_power hy rfl)
  · exact (div_le_one (by exact_mod_cast hy.1 : (0 : ℝ) < y.length) |>.mpr
      (by exact_mod_cast (le_of_not_ge h))).trans unit

/-- At positive lengths there is a genuine maximum of the fractional exponents. -/
theorem byLength_greatest (w : ℕ → α) (hn : 0 < n) :
    IsGreatest (factorValues w n) (byLength w n) := by
  constructor
  · obtain ⟨s,p,m,hp,rfl,h,_,he⟩ := attained w hn
    refine ⟨s,le_antisymm (E_le_byLength w s hn) ?_⟩
    rw [he]
    exact period_le_E hp h
  · rintro _ ⟨s,rfl⟩
    exact E_le_byLength w s hn

theorem maxE_eq (w : ℕ → α) (hn : 0 < n) : maxE w n = byLength w n := by
  have hg := byLength_greatest w hn
  exact hg.isLUB.csSup_eq ⟨_,hg.1⟩

theorem eventual_eq (w : ℕ → α) : ∀ᶠ n in atTop, maxE w n = byLength w n :=
  (eventually_ge_atTop 1).mono fun _ hn => maxE_eq w hn

theorem finiteACE_iff : FiniteACE w ↔ (thresholds w).Nonempty := by
  rw [finite_iff]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,(h.and (eventual_eq w)).mono fun _ ⟨h₁,h₂⟩ => h₂ ▸ h₁⟩
  · rintro ⟨x,h⟩
    exact ⟨x,(h.and (eventual_eq w)).mono fun _ ⟨h₁,h₂⟩ => h₂.symm ▸ h₁⟩

theorem ACE_eq (hw : FiniteACE w) : ACE w = ace w :=
  (limsup_congr (eventual_eq w)).trans (ace_eq_limsup (finiteACE_iff.mp hw)).symm

end
end WordSupremum
