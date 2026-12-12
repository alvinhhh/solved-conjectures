import GlueBounds
import GlueDefs
import Mathlib.Algebra.Order.Ring.Int

/-! Finite cutoffs. For n at least the conductor plus twice the greatest atom,
two first atoms can both occur in one factorization of n. This gives a direct
descent of gap bounds, without passing to the graph of factorizations. -/

namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y n l H M D : ℕ}

theorem Valid.cof (h : Valid A B x y) (hA : Cof A) (hB : Cof B) :
    Cof (glue A B x y) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  refine ⟨y*s + x*t + x.pred*y.pred, ?_⟩
  intro n hn
  obtain ⟨a, b, he⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le x y
    (n - (y*s+x*t)) (by simp [h.cop.gcd_eq_one]) (by omega)
  refine ⟨s+b, hs _ (by omega), t+a, ht _ (by omega), ?_⟩
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm y b, Nat.mul_comm x a]
  omega

theorem L_first (hl : l ∈ L A n) (hn : 0 < n) :
    ∃ u, Atom A u ∧ ∃ i, i ∈ L A (n-u) ∧ l = 1+i := by
  obtain ⟨w, hw, rfl, rfl⟩ := hl
  cases w with
  | nil => simp at hn
  | cons u w =>
    refine ⟨u, hw u (by simp), w.length, ?_, Nat.add_comm w.length 1⟩
    rw [List.sum_cons, Nat.add_sub_cancel_left]
    exact ⟨w, fun z hz => hw z (List.mem_cons_of_mem u hz), rfl, rfl⟩

theorem Cof.extr (h : Cof A) : ∃ a b, Extremes A a b := by
  classical
  obtain ⟨s, hs⟩ := h
  obtain ⟨_, hl⟩ := L_nonempty_iff.mpr (hs (s+1) (by omega))
  obtain ⟨u, hu, _⟩ := L_first hl (by omega)
  have hb : ∀ p, Atom A p → p ≤ s+s+1 := by
    intro p hp
    by_contra hgt
    have hf := hp.2.2 (s+1) (hs _ (by omega)) (p-(s+1)) (hs _ (by omega)) (by omega)
    omega
  have hx : ∃ z, Atom A z := ⟨u, hu⟩
  exact ⟨Nat.find hx, Nat.findGreatest (Atom A) (s+s+1), Nat.find_spec hx,
    Nat.findGreatest_spec (hb u hu) hu,
    fun p hp => ⟨Nat.find_min' hx hp, Nat.le_findGreatest (hb p hp) hp⟩⟩

/-- The gap bound need only be checked below H+2M. -/
theorem bounds_of_cutoff (hs : ∀ n ≥ H, n ∈ A)
    (hm : ∀ p, Atom A p → p ≤ M) (h0 : 0 < M)
    (hsmall : ∀ n < H+2*M, BoundedGaps (L A n) D) : Bounds A D := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < H+2*M
    · exact hsmall n hlt
    rintro d ⟨c, h₁, h₂, hd, hg⟩
    by_contra hlarge
    have hD : D < d := by omega
    obtain ⟨u, hu, i, hi, he⟩ := L_first h₁ (by omega)
    obtain ⟨v, hv, j, hj, hf⟩ := L_first h₂ (by omega)
    have hmu := hm u hu
    have hmv := hm v hv
    have hu0 := hu.1
    have hv0 := hv.1
    obtain ⟨k, hk⟩ := L_nonempty_iff.mpr (hs (n-u-v) (by omega))
    have hki : 1+k ∈ L A (n-u) := by
      have h' := L_add hv.one hk
      rwa [show v+(n-u-v) = n-u by omega] at h'
    have hkj : 1+k ∈ L A (n-v) := by
      have h' := L_add hu.one hk
      rwa [show u+(n-u-v) = n-v by omega] at h'
    have hsub : ∀ p, Atom A p → ∀ z ∈ L A (n-p), 1+z ∈ L A n := by
      intro p hp z hz
      have h' := L_add hp.one hz
      have := hm p hp
      rwa [show p+(n-p) = n by omega] at h'
    have hkc := (ih (n-u) (by omega)).cut (hsub u hu) hg hD hi hki he.ge
    have hjc := (ih (n-v) (by omega)).cut (hsub v hv) hg hD hkj hj hkc
    omega

theorem sharp_of_cutoff (hs : ∀ n ≥ H, n ∈ A)
    (hm : ∀ p, Atom A p → p ≤ M) (h0 : 0 < M) :
    ∃ D, Bounds A D ∧ (D = 0 ∨ ∃ n < H+2*M, Gap (L A n) D) := by
  classical
  let P := fun d => d = 0 ∨ ∃ n < H+2*M, Gap (L A n) d
  let D := Nat.findGreatest P (H+2*M)
  have hP : P D := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl : P 0)
  refine ⟨D, bounds_of_cutoff hs hm h0 ?_, hP⟩
  intro n hn d hd
  have hle : d ≤ H+2*M := by
    obtain ⟨a, _, ha, _⟩ := hd
    have := (L_info ha).2
    omega
  exact Nat.le_findGreatest hle (Or.inr ⟨n, hn, hd⟩ : P d)

theorem Cof.sharp (h : Cof A) : ∃ D, Sharp A D := by
  obtain ⟨a, b, _, hb, hm⟩ := h.extr
  obtain ⟨s, hs⟩ := h
  obtain ⟨D, hD, hd⟩ := sharp_of_cutoff hs (fun p hp => (hm p hp).2) hb.1
  refine ⟨D, hD, ?_⟩
  rcases hd with hd | ⟨n, _, hn⟩
  · exact Or.inl hd
  · exact Or.inr ⟨n, hn⟩

#print axioms Gluing.Valid.cof
#print axioms Gluing.Cof.extr
#print axioms Gluing.bounds_of_cutoff
#print axioms Gluing.sharp_of_cutoff
#print axioms Gluing.Cof.sharp

end Gluing
