import SevenCompact
import SevenConvex

/-! Global optimum for the remaining-time equations, including all equality cases. -/
namespace SevenCoupons
noncomputable section
open Finset

def OptimalMass (a : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ ∀ b : ℝ, 0 < b → b < 1 → meanAt a ≤ meanAt b

theorem best_clock_le (R : Value) (hb : Best R) (p : Law) (W : Value) (h : Clock p W) :
    R univ ≤ W univ :=
  hb p W h.valid h.empty fun s => (h.recurs s).ge

theorem block_of_best (p : Law) (R : Value) (h : Clock p R) (hb : Best R) :
    ∃ x : Triple, OptimalMass (p x) ∧ p = blockLaw x (p x) ∧ R univ = meanAt (p x) := by
  obtain ⟨W,hw,ht⟩ := family_clock sampleTriple (49/100) (by norm_num) (by norm_num)
  have hu := (best_clock_le R hb _ W hw).trans (ht.trans_le reference_mean.le)
  obtain ⟨x,hx,hy,hp⟩ := optimal_form p R h hu hb
  have he := block_expected x (p x) hx hy R (by rw [← hp]; exact h)
  refine ⟨x,⟨hx,hy,?_⟩,hp,he⟩
  intro b h₀ h₁
  obtain ⟨V,hv,hb'⟩ := family_clock x b h₀ h₁
  exact he.symm.trans_le ((best_clock_le R hb _ V hv).trans_eq hb')

theorem mass_unique (a b : ℝ) (ha : OptimalMass a) (hb : OptimalMass b) : a = b := by
  by_contra hne
  have hm := mean_midpoint a b ha.1 hb.1 ha.2.1 hb.2.1 hne
  have hx : 0 < (a+b)/2 := by linarith [ha.1,hb.1]
  have hy : (a+b)/2 < 1 := by linarith [ha.2.1,hb.2.1]
  linarith only [hm,ha.2.2 _ hx hy,hb.2.2 _ hx hy]

theorem one_mass : ∃! a : ℝ, OptimalMass a := by
  obtain ⟨p,R,h,_,hb⟩ := minimum_clock
  obtain ⟨x,hx,_,_⟩ := block_of_best p R h hb
  exact ⟨p x,hx,fun b h' => mass_unique b _ h' hx⟩

theorem minimum_bound (a : ℝ) (ha : OptimalMass a) (q : Law) (U : Value)
    (hq : Distribution q) (he : U ∅ = 0) (hu : ∀ s, indicator s ≤ loss q U s) :
    meanAt a ≤ U univ := by
  obtain ⟨p,R,h,_,hb⟩ := minimum_clock
  obtain ⟨x,hx,_,ht⟩ := block_of_best p R h hb
  rw [mass_unique a _ ha hx,← ht]
  exact hb q U hq he hu

theorem minimum_iff (a : ℝ) (ha : OptimalMass a) (p : Law) (R : Value) (h : Clock p R) :
    R univ = meanAt a ↔ ∃ x : Triple, p = blockLaw x a := by
  constructor
  · intro he
    have hb : Best R := fun q U hq he' hu => he.trans_le (minimum_bound a ha q U hq he' hu)
    obtain ⟨x,hx,hp,_⟩ := block_of_best p R h hb
    exact ⟨x,by rw [mass_unique a _ ha hx]; exact hp⟩
  · rintro ⟨x,rfl⟩
    exact block_expected x a ha.1 ha.2.1 R h

theorem optimal_mean :
    ∃! a : ℝ, OptimalMass a ∧
      (∀ x : Triple, ∃ R : Value, Clock (blockLaw x a) R ∧ R univ = meanAt a) ∧
      ∀ (p : Law) (R : Value), Clock p R →
        meanAt a ≤ R univ ∧ (R univ = meanAt a ↔ ∃ x : Triple, p = blockLaw x a) := by
  obtain ⟨a,ha,hu⟩ := one_mass
  refine ⟨a,⟨ha,fun x => family_clock x a ha.1 ha.2.1,?_⟩,fun b hb => hu b hb.1⟩
  intro p R h
  exact ⟨minimum_bound a ha p R h.valid h.empty (fun s => (h.recurs s).ge),
    minimum_iff a ha p R h⟩

end
end SevenCoupons
