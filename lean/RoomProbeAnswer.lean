import RoomProbeCount
import RoomProbeComplete
import RoomProbeBudget
import RoomProbeCycle

/-!
# Fooling theorem for threshold-stable roommates

`exists_blocking_instance` is the static core of the lower bound: from any realizable state
of revealed entries in which fewer than `n / 4` rows exceed the cap and every other row obeys
the adversary invariant, and from any perfect matching, there is a genuine instance agreeing
with every revealed entry in which some pair blocks with both improvements at least `n - 1`.

`probe_lower_bound_core` transfers this to decision trees: if the entries probed by the run
on an instance `I0` satisfy the invariant, then on another instance the algorithm performs
the same run and returns the same output, which is not `(n - 1)`-stable there.
-/

namespace RoomProbe

private def patch {n : Nat} (I0 : Instance n) (u v : Agent n) (gu gv : Agent n ≃ Agent n)
    (x : Agent n) : Agent n ≃ Agent n :=
  if x = u then gu else if x = v then gv else I0.rank x

private theorem patch_left {n : Nat} (I0 : Instance n) (u v : Agent n)
    (gu gv : Agent n ≃ Agent n) : patch I0 u v gu gv u = gu :=
  ite_eq_left rfl

private theorem patch_right {n : Nat} (I0 : Instance n) (u v : Agent n)
    (gu gv : Agent n ≃ Agent n) (huv : u ≠ v) : patch I0 u v gu gv v = gv := by
  unfold patch
  rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl]

private theorem patch_other {n : Nat} (I0 : Instance n) (u v : Agent n)
    (gu gv : Agent n ≃ Agent n) (x : Agent n) (hxu : x ≠ u) (hxv : x ≠ v) :
    patch I0 u v gu gv x = I0.rank x := by
  unfold patch
  rw [ite_eq_right hxu, ite_eq_right hxv]

/-- Static fooling theorem.  `K` is a realizable state of revealed entries, fewer than `n / 4`
rows lie outside the invariant `Light K h`, and `M` is any perfect matching.  Then some genuine
instance agrees with all of `K` and has a pair blocking `M` with strength `n - 1`. -/
theorem exists_blocking_instance {n : Nat} (h : Nat) (hh : 8 * h ≤ n) (hn : 8 ≤ n)
    (K : Knowledge n) (I0 : Instance n) (hI0 : Consistent I0 K) (M : Matching n)
    (Heavy : Finset (Agent n)) (hHeavy : 4 * Heavy.card < n)
    (hLight : ∀ a, a ∉ Heavy → Light K h a) :
    ∃ I : Instance n, Consistent I K ∧ ∃ u v, Blocks I M (n - 1) u v := by
  classical
  obtain ⟨S, hScard, hS⟩ := exists_candidates M K h Heavy hLight
  have hout : ∀ u ∈ S,
      (S.filter (fun w => w ∈ revealed K u ∨ w = M.partner u)).card ≤ h + 1 := by
    intro u hu
    have hL := (hS u hu).1
    have hsub : S.filter (fun w => w ∈ revealed K u ∨ w = M.partner u) ⊆
        insert (M.partner u) (revealed K u) := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with h1 | h1
      · exact Finset.mem_insert_of_mem h1
      · rw [h1]
        exact Finset.mem_insert_self _ _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (M.partner u) (revealed K u)
    have h3 := hL.1
    omega
  obtain ⟨u, hu, v, hv, huv, hEuv, hEvu⟩ :=
    exists_free_pair S (fun x w => w ∈ revealed K x ∨ w = M.partner x) (h + 1) hout (by omega)
  have hvRu : v ∉ revealed K u := fun hm => hEuv (Or.inl hm)
  have hvpu : v ≠ M.partner u := fun hm => hEuv (Or.inr hm)
  have huRv : u ∉ revealed K v := fun hm => hEvu (Or.inl hm)
  have hupv : u ≠ M.partner v := fun hm => hEvu (Or.inr hm)
  obtain ⟨hLu, hFu⟩ := hS u hu
  obtain ⟨hLv, hFv⟩ := hS v hv
  have hpu : M.partner u ∈ revealed K u → n + h ≤ (I0.rank u (M.partner u)).val := by
    intro hm
    obtain ⟨r, hr⟩ := (mem_revealed.mp hm).2
    rcases hLu.2 (M.partner u) r (M.irrefl u) hr with h1 | h1
    · rw [hI0 u _ r hr]
      exact h1
    · exact absurd h1 hFu
  have hpv : M.partner v ∈ revealed K v → n + h ≤ (I0.rank v (M.partner v)).val := by
    intro hm
    obtain ⟨r, hr⟩ := (mem_revealed.mp hm).2
    rcases hLv.2 (M.partner v) r (M.irrefl v) hr with h1 | h1
    · rw [hI0 v _ r hr]
      exact h1
    · exact absurd h1 hFv
  obtain ⟨gu, hgua, hguR, hgup, hguv⟩ :=
    row_completion h hh hn (I0.rank u) u (M.partner u) v (revealed K u) hLu.1
      (Ne.symm huv) hvRu (M.irrefl u) (Ne.symm hvpu) hpu
  obtain ⟨gv, hgva, hgvR, hgvp, hgvu⟩ :=
    row_completion h hh hn (I0.rank v) v (M.partner v) u (revealed K v) hLv.1
      huv huRv (M.irrefl v) (Ne.symm hupv) hpv
  have hself : ∀ x, (patch I0 u v gu gv x x).val = 0 := by
    intro x
    by_cases hxu : x = u
    · rw [hxu, patch_left, hgua]
      exact I0.self u
    · by_cases hxv : x = v
      · rw [hxv, patch_right I0 u v gu gv huv, hgva]
        exact I0.self v
      · rw [patch_other I0 u v gu gv x hxu hxv]
        exact I0.self x
  obtain ⟨I, hI⟩ : ∃ I : Instance n, ∀ x, I.rank x = patch I0 u v gu gv x :=
    ⟨⟨patch I0 u v gu gv, hself⟩, fun _ => rfl⟩
  have hIu : I.rank u = gu := by
    rw [hI, patch_left]
  have hIv : I.rank v = gv := by
    rw [hI, patch_right I0 u v gu gv huv]
  have hIo : ∀ x, x ≠ u → x ≠ v → I.rank x = I0.rank x := by
    intro x hxu hxv
    rw [hI, patch_other I0 u v gu gv x hxu hxv]
  have hcons : Consistent I K := by
    intro x b r hr
    by_cases hxu : x = u
    · rw [hxu] at hr
      rw [hxu, hIu]
      by_cases hbu : b = u
      · rw [hbu] at hr
        rw [hbu, hgua]
        exact hI0 u u r hr
      · rw [hguR b (mem_revealed.mpr ⟨hbu, ⟨r, hr⟩⟩)]
        exact hI0 u b r hr
    · by_cases hxv : x = v
      · rw [hxv] at hr
        rw [hxv, hIv]
        by_cases hbv : b = v
        · rw [hbv] at hr
          rw [hbv, hgva]
          exact hI0 v v r hr
        · rw [hgvR b (mem_revealed.mpr ⟨hbv, ⟨r, hr⟩⟩)]
          exact hI0 v b r hr
      · rw [hIo x hxu hxv]
        exact hI0 x b r hr
  refine ⟨I, hcons, u, v, ?_⟩
  unfold Blocks
  refine ⟨huv, Ne.symm hvpu, ?_, ?_⟩
  · rw [hIu]
    omega
  · rw [hIv]
    omega

/-- Two instances that agree on every entry probed by the run on the second one produce the
same output and the same number of probes. -/
theorem run_congr {n : Nat} (I I0 : Instance n) (T : Algo n)
    (hP : ∀ x y, Algo.Probed I0 T x y → I.rank x y = I0.rank x y) :
    Algo.run I T = Algo.run I0 T := by
  induction T with
  | out f => rfl
  | rankOf a b k ih =>
    have hab : I.rank a b = I0.rank a b :=
      hP a b ((Algo.probed_rankOf I0 a b k a b).mpr (Or.inl ⟨rfl, rfl⟩))
    have hk := ih (I0.rank a b)
      (fun x y hxy => hP x y ((Algo.probed_rankOf I0 a b k x y).mpr (Or.inr hxy)))
    rw [Algo.run_rankOf, Algo.run_rankOf, hab, hk]
  | nameAt a p k ih =>
    have hab : I.rank a ((I0.rank a).symm p) = I0.rank a ((I0.rank a).symm p) :=
      hP a _ ((Algo.probed_nameAt I0 a p k a _).mpr (Or.inl ⟨rfl, rfl⟩))
    have hsym : (I.rank a).symm p = (I0.rank a).symm p := by
      rw [Equiv.symm_apply_eq, hab, Equiv.apply_symm_apply]
    have hk := ih ((I0.rank a).symm p)
      (fun x y hxy => hP x y ((Algo.probed_nameAt I0 a p k x y).mpr (Or.inr hxy)))
    rw [Algo.run_nameAt, Algo.run_nameAt, hsym, hk]

/-- The run of an algorithm on an instance is consistent with what it has learned. -/
theorem knowledge_consistent {n : Nat} (I0 : Instance n) (T : Algo n) :
    Consistent I0 (Algo.knowledge I0 T) := by
  intro a b r hr
  rw [Algo.knowledge_apply] at hr
  by_cases hP : Algo.Probed I0 T a b
  · rw [ite_eq_left hP] at hr
    exact Option.some.inj hr
  · rw [ite_eq_right hP] at hr
    cases hr

/-- Lower bound core for deterministic adaptive algorithms.  Suppose that on the instance `I0`
the algorithm outputs the perfect matching `M`, that fewer than `n / 4` rows exceed the cap,
and that every other row obeys the adversary invariant with respect to the probed entries.
Then there is an instance on which the algorithm makes exactly the same probes and returns the
same output, although `M` is not `(n - 1)`-stable there. -/
theorem probe_lower_bound_core {n : Nat} (h : Nat) (hh : 8 * h ≤ n) (hn : 8 ≤ n)
    (T : Algo n) (I0 : Instance n) (M : Matching n)
    (Heavy : Finset (Agent n)) (hHeavy : 4 * Heavy.card < n)
    (hLight : ∀ a, a ∉ Heavy → Light (Algo.knowledge I0 T) h a) :
    ∃ I : Instance n, Algo.run I T = Algo.run I0 T ∧ ¬ Stable I M (n - 1) := by
  obtain ⟨I, hI, u, v, hb⟩ :=
    exists_blocking_instance h hh hn (Algo.knowledge I0 T) I0 (knowledge_consistent I0 T) M
      Heavy hHeavy hLight
  refine ⟨I, run_congr I I0 T (fun x y hxy => ?_), fun hst => hst u v hb⟩
  apply hI x y (I0.rank x y)
  rw [Algo.knowledge_apply, ite_eq_left hxy]

/-- An algorithm is correct when on every instance its output is the partner map of a perfect
matching that is `(n - 1)`-stable for that instance. -/
def Correct {n : Nat} (T : Algo n) : Prop :=
  ∀ I : Instance n, ∃ M : Matching n, (Algo.run I T).1 = M.partner ∧ Stable I M (n - 1)

private theorem matching_eq {n : Nat} (M N : Matching n) (hMN : M.partner = N.partner) :
    M = N := by
  obtain ⟨p, hp1, hp2⟩ := M
  obtain ⟨q, hq1, hq2⟩ := N
  have hpq : p = q := hMN
  subst hpq
  rfl

/-- A correct algorithm admits no instance whose run leaves fewer than `n / 4` rows above the
cap while all other rows obey the adversary invariant. -/
theorem correct_forces_heavy_rows {n : Nat} (h : Nat) (hh : 8 * h ≤ n) (hn : 8 ≤ n)
    (T : Algo n) (hT : Correct T) (I0 : Instance n)
    (Heavy : Finset (Agent n)) (hLight : ∀ a, a ∉ Heavy → Light (Algo.knowledge I0 T) h a) :
    n ≤ 4 * Heavy.card := by
  apply Classical.byContradiction
  intro hc
  obtain ⟨M, hM, -⟩ := hT I0
  obtain ⟨I, hrun, hns⟩ :=
    probe_lower_bound_core h hh hn T I0 M Heavy (Nat.lt_of_not_le hc) hLight
  obtain ⟨N, hN, hst⟩ := hT I
  have hMN : M = N := matching_eq M N (by rw [← hM, ← hN, hrun])
  rw [← hMN] at hst
  exact hns hst

/-- Probe lower bound for a general cap `h` with `8 * h ≤ n < 8 * (h + 1)`.  Let `T` be a
correct algorithm and `I0` an instance such that in every row with at most `h` revealed names
each revealed name is forward or has rank at least `n + h`.  Then the run on `I0` makes at
least `n * n / 32` probes. -/
theorem correct_probe_bound {n : Nat} (h : Nat) (hh : 8 * h ≤ n) (hh2 : n < 8 * (h + 1))
    (hn : 8 ≤ n) (T : Algo n) (hT : Correct T) (I0 : Instance n)
    (hinv : ∀ a, (revealed (Algo.knowledge I0 T) a).card ≤ h → ∀ b r, b ≠ a →
      Algo.knowledge I0 T a b = some r → n + h ≤ r.val ∨ Forward a b) :
    n * n ≤ 32 * (Algo.run I0 T).2 := by
  apply Classical.byContradiction
  intro hc
  have hlt : 32 * (Algo.run I0 T).2 < n * n := Nat.lt_of_not_le hc
  have h4 := heavy_count_bound n h (Algo.run I0 T).2 _ hh2 (heavy_card_mul_le I0 T h) hlt
  have h5 := correct_forces_heavy_rows h hh hn T hT I0
    (Finset.univ.filter (fun a => h < (revealed (Algo.knowledge I0 T) a).card))
    (fun a ha => by
      have hle : (revealed (Algo.knowledge I0 T) a).card ≤ h :=
        Nat.le_of_not_lt (fun hgt => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩))
      exact ⟨hle, hinv a hle⟩)
  omega

/-- Probe lower bound with the cap `n / 8`.  A correct deterministic algorithm makes at least
`n * n / 32` probes on every instance on which its run obeys the adversary invariant: in each
row with at most `n / 8` revealed names, every revealed name is forward or has rank at least
`n + n / 8`. -/
theorem probe_lower_bound {n : Nat} (hn : 8 ≤ n) (T : Algo n) (hT : Correct T)
    (I0 : Instance n)
    (hinv : ∀ a, (revealed (Algo.knowledge I0 T) a).card ≤ n / 8 → ∀ b r, b ≠ a →
      Algo.knowledge I0 T a b = some r → n + n / 8 ≤ r.val ∨ Forward a b) :
    n * n ≤ 32 * (Algo.run I0 T).2 :=
  correct_probe_bound (n / 8) (by omega) (by omega) hn T hT I0 hinv

/-- The adversary invariant of a run: in each row with at most `n / 8` revealed names, every
revealed name is forward or has rank at least `n + n / 8`. -/
def RunInvariant {n : Nat} (I0 : Instance n) (T : Algo n) : Prop :=
  ∀ a, (revealed (Algo.knowledge I0 T) a).card ≤ n / 8 → ∀ b r, b ≠ a →
    Algo.knowledge I0 T a b = some r → n + n / 8 ≤ r.val ∨ Forward a b

/-- The statement that the two oracle adversary succeeds against every algorithm.  This is the
dynamic part of the argument and is used below only as an explicit hypothesis. -/
def AdversarySucceeds (n : Nat) : Prop :=
  ∀ T : Algo n, ∃ I0 : Instance n, RunInvariant I0 T

/-- Worst-case form, conditional on the adversary: every correct deterministic algorithm makes
at least `n * n / 32` probes on some instance. -/
theorem worst_case_probes_of_adversary {n : Nat} (hn : 8 ≤ n) (hadv : AdversarySucceeds n)
    (T : Algo n) (hT : Correct T) : ∃ I0 : Instance n, n * n ≤ 32 * (Algo.run I0 T).2 := by
  obtain ⟨I0, hI0⟩ := hadv T
  exact ⟨I0, probe_lower_bound hn T hT I0 hI0⟩

end RoomProbe

#print axioms RoomProbe.exists_blocking_instance
#print axioms RoomProbe.run_congr
#print axioms RoomProbe.knowledge_consistent
#print axioms RoomProbe.probe_lower_bound_core
#print axioms RoomProbe.Correct
#print axioms RoomProbe.correct_forces_heavy_rows
#print axioms RoomProbe.correct_probe_bound
#print axioms RoomProbe.probe_lower_bound
#print axioms RoomProbe.RunInvariant
#print axioms RoomProbe.AdversarySucceeds
#print axioms RoomProbe.worst_case_probes_of_adversary
