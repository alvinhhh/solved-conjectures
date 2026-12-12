import GlueDefs
import GlueFibres
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Intrinsic length density and the separated fibre criterion. -/

namespace Gluing

variable {A : AddSubmonoid ℕ} {S : Set ℕ} {D n m a b u v k : ℕ}

/-- Only used for fibres containing at least two distinct lengths. -/
noncomputable def fibreDensity (S : Set ℕ) : ℝ :=
  ((S.ncard - 1 : ℕ) : ℝ) / ((sSup S - sInf S : ℕ) : ℝ)

noncomputable def lengthDensity (A : AddSubmonoid ℕ) : ℝ :=
  sInf {r : ℝ | ∃ n, Two (L A n) ∧ r = fibreDensity (L A n)}

private noncomputable def rankBelow (S : Set ℕ) (x : ℕ) : ℕ :=
  (S ∩ Set.Iio x).ncard

private theorem rank_step (hf : S.Finite) (ha : a ∈ S) (hab : a < b)
    (hn : ∀ t ∈ S, a < t → b ≤ t) :
    rankBelow S b = rankBelow S a + 1 := by
  have he : S ∩ Set.Iio b = insert a (S ∩ Set.Iio a) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨ht, htb⟩
      have := hn t ht
      exact (eq_or_ne t a).imp_right fun h => ⟨ht, by omega⟩
    · rintro (rfl | ⟨ht, hta⟩)
      · exact ⟨ha, hab⟩
      · exact ⟨ht, hta.trans hab⟩
  unfold rankBelow
  rw [he, Set.ncard_insert_of_notMem (by simp) (hf.inter_of_left _)]

/-- Telescope the gap inequalities from a to b by removing the last gap. -/
private theorem rank_bounds (hf : S.Finite) (hg : BoundedGaps S D)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    b + rankBelow S a * D ≤ a + rankBelow S b * D ∧
    (Sep S D → a + rankBelow S b * D ≤ b + rankBelow S a * D) := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    let p := Nat.findGreatest (fun t => t ∈ S) (b - 1)
    have hp : p ∈ S := Nat.findGreatest_spec (show a ≤ b-1 by omega) ha
    have hpb : p < b := by
      have : p ≤ b - 1 := Nat.findGreatest_le _
      omega
    have hap : a ≤ p := Nat.le_findGreatest (show a ≤ b-1 by omega) ha
    have hn : ∀ t ∈ S, p < t → b ≤ t := by
      intro t ht hpt
      by_contra h
      have : t ≤ p := Nat.le_findGreatest (by omega : t ≤ b - 1) ht
      omega
    have hgap : Gap S (b-p) := by
      refine ⟨p, hp, ?_, by omega, ?_⟩
      · rwa [Nat.add_sub_of_le hpb.le]
      · rw [Nat.add_sub_of_le hpb.le]
        exact hn
    have hD := hg _ hgap
    obtain ⟨h₁, h₂⟩ := ih p hpb hp hap
    rw [rank_step hf hp hpb hn, Nat.succ_mul]
    refine ⟨by omega, fun hs => ?_⟩
    have := h₂ hs
    have := hs p hp b hb hpb
    omega

private theorem rank_ends (hf : S.Finite) (hne : S.Nonempty) (hbd : BddAbove S) :
    rankBelow S (sInf S) = 0 ∧ rankBelow S (sSup S) = S.ncard - 1 := by
  have he : S ∩ Set.Iio (sInf S) = ∅ := by
    ext x
    exact iff_of_false (fun h => (not_lt_of_ge (Nat.sInf_le h.1)) h.2) (by simp)
  have ht : insert (sSup S) (S ∩ Set.Iio (sSup S)) = S := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Iio]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact Nat.sSup_mem hne hbd
      · exact hx
    · intro hx
      exact (le_csSup hbd hx).eq_or_lt.imp_right fun h => ⟨hx, h⟩
  have hc := congrArg Set.ncard ht
  rw [Set.ncard_insert_of_notMem (by simp) (hf.inter_of_left _)] at hc
  unfold rankBelow
  rw [he, Set.ncard_empty]
  exact ⟨rfl, by omega⟩

private theorem short_step (hf : S.Finite) (hg : BoundedGaps S D)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hs : b < a + D) :
    b + rankBelow S a * D + 1 ≤ a + rankBelow S b * D := by
  have h := (rank_bounds hf hg ha hb hab.le).1
  have hr : rankBelow S a + 1 ≤ rankBelow S b := by
    by_contra h'
    have := Nat.mul_le_mul_right D (show rankBelow S b ≤ rankBelow S a by omega)
    omega
  have := Nat.mul_le_mul_right D hr
  rw [Nat.succ_mul] at this
  omega

private theorem copies_length (hu : u ∈ L A m) (k : ℕ) : k*u ∈ L A (k*m) := by
  induction k with
  | zero => simpa using L_nil A
  | succ k ih => simpa only [Nat.succ_mul] using L_add ih hu

/-- Replace one copy of u by v at each step, keeping the ambient fibre fixed. -/
private theorem short_chain (hg : BoundedGaps (L A n) D)
    (hu : u ∈ L A m) (hv : v ∈ L A m) (huv : u < v) (hs : v < u+D)
    {r l : ℕ} (hl : l ∈ L A r) (hn : n = k*m+r) :
    k*u+l ∈ L A n ∧ ∃ b ∈ L A n,
      b + rankBelow (L A n) (k*u+l) * D + k ≤ k*u+l + rankBelow (L A n) b * D := by
  induction k generalizing r l with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add] at hn ⊢
    subst r
    exact ⟨hl, l, hl, by omega⟩
  | succ k ih =>
    have ha : (k+1)*u+l ∈ L A n := hn.symm ▸ L_add (copies_length hu (k+1)) hl
    obtain ⟨hc, b, hb, hcb⟩ := ih (L_add hv hl) (by rw [hn, Nat.succ_mul, Nat.add_assoc])
    have hac := short_step (L_finite A n) hg ha hc
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
    exact ⟨ha, b, hb, by omega⟩

private theorem fibre_bdd (A : AddSubmonoid ℕ) (n : ℕ) : BddAbove (L A n) :=
  ⟨n, fun _ h => (L_info h).2⟩

private theorem span_deficit (hg : BoundedGaps (L A n) D)
    (ha : a ∈ L A n) (hb : b ∈ L A n)
    (hk : b + rankBelow (L A n) a * D + k ≤ a + rankBelow (L A n) b * D) :
    sSup (L A n) - sInf (L A n) + k ≤ ((L A n).ncard - 1) * D := by
  have hf := L_finite A n
  have hbd := fibre_bdd A n
  have hne : (L A n).Nonempty := ⟨a, ha⟩
  have hlo := (rank_bounds hf hg (Nat.sInf_mem hne) ha (Nat.sInf_le ha)).1
  have hhi := (rank_bounds hf hg hb (Nat.sSup_mem hne hbd) (le_csSup hbd hb)).1
  obtain ⟨hl, hr⟩ := rank_ends hf hne hbd
  rw [hl, Nat.zero_mul] at hlo
  rw [hr] at hhi
  have := Nat.sInf_le ha
  have := le_csSup hbd ha
  omega

private theorem short_pair (hw : ¬ Witness A D) (ht : Two (L A n)) :
    ∃ u ∈ L A n, ∃ v ∈ L A n, u < v ∧ v < u+D := by
  have hs : ¬ Sep (L A n) D := fun h => hw ⟨n, ht, h⟩
  simpa only [Sep, not_forall, not_le, exists_prop] using hs

/-- With conductor c and a short pair at m, at least n/(c+2m) units of
deficit are available. Below c+m the fibre's own short pair suffices. -/
private theorem uniform_deficit (hA : Cof A) (hg : Bounds A D) (hw : ¬ Witness A D)
    (ht : Two (L A m)) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, Two (L A n) →
      ∃ k : ℕ, n ≤ k*C ∧
        sSup (L A n) - sInf (L A n) + k ≤ ((L A n).ncard - 1) * D := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨u, hu, v, hv, huv, hs⟩ := short_pair hw ht
  have hm : 0 < m := by have := (L_info hv).2; omega
  refine ⟨c+m+m, by omega, ?_⟩
  intro n htwo
  by_cases h : n < c+m
  · obtain ⟨a, ha, b, hb, hab, hshort⟩ := short_pair hw htwo
    exact ⟨1, by rw [Nat.one_mul]; omega,
      span_deficit (hg n) ha hb (short_step (L_finite A n) (hg n) ha hb hab hshort)⟩
  let k := (n-c)/m
  have hk : k*m ≤ n-c := Nat.div_mul_le_self _ _
  have hlt : n-c < k*m+m := by
    have := Nat.lt_mul_div_succ (n-c) hm
    rwa [Nat.mul_comm, Nat.succ_mul] at this
  have hkpos : 1 ≤ k := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.one_mul]; omega)
  obtain ⟨l, hl⟩ := L_nonempty_iff.mpr (hc (n-k*m) (by omega))
  obtain ⟨ha, b, hb, hchain⟩ := short_chain (k := k) (hg n) hu hv huv hs hl (by omega)
  refine ⟨k, ?_, span_deficit (hg n) ha hb hchain⟩
  have hmul := Nat.mul_le_mul_right (c+m) hkpos
  rw [Nat.one_mul] at hmul
  rw [Nat.mul_add k (c+m)]
  omega

private theorem span_pos (ht : Two (L A n)) : 0 < sSup (L A n) - sInf (L A n) := by
  obtain ⟨a, ha, b, hb, hab⟩ := ht
  exact Nat.sub_pos_of_lt ((Nat.sInf_le ha).trans_lt (hab.trans_le (le_csSup (fibre_bdd A n) hb)))

theorem fibreDensity_lower (hg : BoundedGaps (L A n) D) (hp : 0 < D)
    (ht : Two (L A n)) : 1 / (D : ℝ) ≤ fibreDensity (L A n) := by
  obtain ⟨a, ha, _⟩ := id ht
  have h := span_deficit (k := 0) hg ha ha (by omega)
  rw [Nat.add_zero] at h
  unfold fibreDensity
  rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast span_pos ht), one_mul]
  exact_mod_cast h

theorem fibreDensity_eq (hg : BoundedGaps (L A n) D) (hp : 0 < D)
    (ht : Two (L A n)) (hs : Sep (L A n) D) : fibreDensity (L A n) = 1 / (D : ℝ) := by
  refine le_antisymm ?_ (fibreDensity_lower hg hp ht)
  have hf := L_finite A n
  have hbd := fibre_bdd A n
  obtain ⟨a, ha, _⟩ := id ht
  have hne : (L A n).Nonempty := ⟨a, ha⟩
  have hmax := Nat.sSup_mem hne hbd
  have h := (rank_bounds hf hg (Nat.sInf_mem hne) hmax (Nat.sInf_le hmax)).2 hs
  obtain ⟨hl, hr⟩ := rank_ends hf hne hbd
  rw [hl, hr, Nat.zero_mul] at h
  have h' : ((L A n).ncard - 1) * D ≤ sSup (L A n) - sInf (L A n) := by omega
  unfold fibreDensity
  rw [div_le_div_iff₀ (by exact_mod_cast span_pos ht) (by exact_mod_cast hp), one_mul]
  exact_mod_cast h'

private theorem sharp_two (hD : Sharp A D) (hp : 0 < D) : ∃ n, Two (L A n) := by
  obtain h | ⟨n, a, ha, hb, _, _⟩ := hD.2
  · omega
  exact ⟨n, a, ha, a+D, hb, by omega⟩

theorem lengthDensity_lower (hD : Sharp A D) (hp : 0 < D) :
    1 / (D : ℝ) ≤ lengthDensity A := by
  obtain ⟨n, ht⟩ := sharp_two hD hp
  refine le_csInf ⟨_, n, ht, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  exact fibreDensity_lower (hD.1 m) hp hm

theorem lengthDensity_le_fibre (hD : Sharp A D) (hp : 0 < D)
    (ht : Two (L A n)) : lengthDensity A ≤ fibreDensity (L A n) := by
  refine csInf_le ⟨1 / (D : ℝ), ?_⟩ ⟨n, ht, rfl⟩
  rintro _ ⟨m, hm, rfl⟩
  exact fibreDensity_lower (hD.1 m) hp hm

/-- If no nontrivial fibre is D-separated, the infimum stays strictly
above the reciprocal even if it is not attained. -/
theorem lengthDensity_strict (hA : Cof A) (hD : Sharp A D) (hp : 0 < D)
    (hw : ¬ Witness A D) : 1 / (D : ℝ) < lengthDensity A := by
  obtain ⟨m, ht⟩ := sharp_two hD hp
  obtain ⟨C, hC, hdef⟩ := uniform_deficit hA hD.1 hw ht
  have hpos : (0 : ℝ) < ((D*C : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp hC
  apply lt_of_lt_of_le (b := ((C+1 : ℕ) : ℝ) / ((D*C : ℕ) : ℝ))
  · rw [div_lt_div_iff₀ (by exact_mod_cast hp) hpos, one_mul]
    have h : D*C < (C+1)*D := by rw [Nat.succ_mul, Nat.mul_comm C D]; omega
    exact_mod_cast h
  refine le_csInf ⟨_, m, ht, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨k, hk, hspan⟩ := hdef n hn
  have hmax := (L_info (Nat.sSup_mem (show (L A n).Nonempty from
    by obtain ⟨a, ha, _⟩ := hn; exact ⟨a, ha⟩) (fibre_bdd A n))).2
  have hmul := Nat.mul_le_mul_right C hspan
  rw [Nat.add_mul] at hmul
  have h : (C+1) * (sSup (L A n) - sInf (L A n)) ≤ ((L A n).ncard - 1) * (D*C) := by
    rw [Nat.mul_comm (C+1), Nat.mul_succ, ← Nat.mul_assoc]
    omega
  unfold fibreDensity
  rw [div_le_div_iff₀ hpos (by exact_mod_cast span_pos hn)]
  exact_mod_cast h

theorem lengthDensity_eq_iff_witness (hA : Cof A) (hD : Sharp A D) (hp : 0 < D) :
    lengthDensity A = 1 / (D : ℝ) ↔ Witness A D := by
  constructor
  · intro he
    by_contra hw
    exact (lengthDensity_strict hA hD hp hw).ne he.symm
  · rintro ⟨n, ht, hs⟩
    exact le_antisymm ((lengthDensity_le_fibre hD hp ht).trans
      (fibreDensity_eq (hD.1 n) hp ht hs).le) (lengthDensity_lower hD hp)

theorem lengthDensity_eq_iff_byGaps (hA : Cof A) (hD : Sharp A D) (hp : 0 < D) :
    lengthDensity A = 1 / (D : ℝ) ↔ ByGaps A := by
  rw [lengthDensity_eq_iff_witness hA hD hp]
  refine ⟨fun hw => ⟨D, hD.1, hw⟩, ?_⟩
  rintro ⟨E, hE, n, ht, hs⟩
  have hle : D ≤ E := by
    obtain h | ⟨m, hm⟩ := hD.2
    · omega
    exact hE m D hm
  exact ⟨n, ht, fun a ha b hb hab => (Nat.add_le_add_left hle a).trans (hs a ha b hb hab)⟩

#print axioms Gluing.fibreDensity_lower
#print axioms Gluing.fibreDensity_eq
#print axioms Gluing.lengthDensity_lower
#print axioms Gluing.lengthDensity_le_fibre
#print axioms Gluing.lengthDensity_strict
#print axioms Gluing.lengthDensity_eq_iff_witness
#print axioms Gluing.lengthDensity_eq_iff_byGaps

end Gluing
