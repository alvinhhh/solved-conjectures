import ColourLogActive
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.IntervalCases

/-! Section 3: costs of arcs, witness trees, and Lemma D. -/
namespace ColourFormal
open Classical
variable {V : Type*} (G : SimpleGraph V) (W : Finset V)

/-- weight of a core vertex: itself and its remaining 3-neighbours -/
noncomputable def wgt (v : V) : ℕ := dred G W v + 1 - dQ G W v

/-- `Wit c v w`: the arc `(v, w)` has a witness tree of total weight at most `c`. -/
inductive Wit : ℕ → V → V → Prop
  | base {v w : V} : v ∈ core G W → w ∈ core G W → G.Adj v w → dred G W v ≤ 4 →
      dred G W v + dQ G W v ≤ 6 → Wit 4 v w
  | three {c : ℕ} {v w y : V} : v ∈ core G W → w ∈ core G W → G.Adj v w → dred G W v ≤ 4 →
      dred G W v + dQ G W v ≤ 7 → dred G W v ≤ dQ G W v + 1 → y ≠ w → Wit c y v →
      Wit (c + 2) v w
  | four {c c' : ℕ} {v w y z : V} : v ∈ core G W → w ∈ core G W → G.Adj v w → dred G W v ≤ 4 →
      dred G W v + dQ G W v ≤ 8 → dred G W v ≤ dQ G W v → y ≠ w → z ≠ w → y ≠ z →
      Wit c y v → Wit c' z v → Wit (c + c' + 1) v w

/-- `U` carries a witness tree for the arc `(v, w)` of weight at most `c`. -/
structure Tree (U : Finset V) (v w : V) (c : ℕ) : Prop where
  sub : U ⊆ core G W
  mem : v ∈ U
  conn : ∀ u ∈ U, ∃ i, Within G U v i u
  low : ∀ u ∈ U, dred G W u ≤ 4
  deg : ∀ u ∈ U, u ≠ v → dred G W u + dQ G W u ≤ dg G U u + 5
  arc : dred G W v + dQ G W v ≤ ((nb G U v).filter (fun x => x ≠ w)).card + 6
  wt : ∑ u ∈ U, wgt G W u ≤ c

variable {G W}

theorem Wit.arc {c : ℕ} {v w : V} (h : Wit G W c v w) :
    v ∈ core G W ∧ w ∈ core G W ∧ G.Adj v w ∧ dred G W v ≤ 4 := by
  cases h <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

theorem sum_biUnion_le_sum {X : Finset V} (U : V → Finset V) (f : V → ℕ) :
    ∑ u ∈ X.biUnion U, f u ≤ ∑ x ∈ X, ∑ u ∈ U x, f u := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert a X ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := U a) (s₂ := X.biUnion U) (f := f)
    omega

theorem glueW {v : V} (hv : v ∈ core G W) (hlow : dred G W v ≤ 4) (X : Finset V) (cst : V → ℕ)
    (hX : ∀ x ∈ X, G.Adj v x ∧ ∃ U, Tree G W U x v (cst x)) :
    ∃ U ⊆ core G W, v ∈ U ∧ X ⊆ U ∧ (∀ u ∈ U, ∃ i, Within G U v i u) ∧
      (∀ u ∈ U, dred G W u ≤ 4) ∧
      (∀ u ∈ U, u ≠ v → dred G W u + dQ G W u ≤ dg G U u + 5) ∧
      ∑ u ∈ U, wgt G W u ≤ wgt G W v + ∑ x ∈ X, cst x := by
  have h1 : ∀ x, x ∈ X → ∃ U, Tree G W U x v (cst x) := fun x hx => (hX x hx).2
  choose! U hU using h1
  have hsub : ∀ x ∈ X, U x ⊆ insert v (X.biUnion U) := fun x hx u hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, hu⟩)
  have hvU : v ∈ insert v (X.biUnion U) := Finset.mem_insert_self _ _
  have hcases : ∀ u ∈ insert v (X.biUnion U), u = v ∨ ∃ x ∈ X, u ∈ U x := by
    intro u hu; simpa using hu
  refine ⟨insert v (X.biUnion U), ?_, hvU, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact hv
    · exact (hU x hx).sub hux
  · intro x hx; exact hsub x hx (hU x hx).mem
  · intro u hu
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact ⟨0, .root hvU⟩
    · obtain ⟨i, hw⟩ := (hU x hx).conn u hux
      have h2 : Within G (insert v (X.biUnion U)) v 1 x :=
        .step (.root hvU) (hsub x hx (hU x hx).mem) (hX x hx).1
      exact ⟨1 + i, h2.trans (hw.mono (hsub x hx))⟩
  · intro u hu
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact hlow
    · exact (hU x hx).low u hux
  · intro u hu huv
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact absurd rfl huv
    · by_cases h3 : u = x
      · subst h3
        have h4 := (hU u hx).arc
        have h5 : insert v ((nb G (U u) u).filter (fun x => x ≠ v)) ⊆
            nb G (insert v (X.biUnion U)) u := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_filter, mem_nb] at hz
          rw [mem_nb]
          rcases hz with rfl | hz
          · exact ⟨hvU, (hX u hx).1.symm⟩
          · exact ⟨hsub u hx hz.1.1, hz.1.2⟩
        have h6 := Finset.card_le_card h5
        rw [Finset.card_insert_of_notMem (by simp)] at h6
        unfold dg; omega
      · have h4 := (hU x hx).deg u hux h3
        have := dg_mono G (hsub x hx) u
        omega
  · have h2 : ∑ u ∈ insert v (X.biUnion U), wgt G W u ≤
        wgt G W v + ∑ u ∈ X.biUnion U, wgt G W u := by
      by_cases h : v ∈ X.biUnion U
      · rw [Finset.insert_eq_self.mpr h]; omega
      · rw [Finset.sum_insert h]
    have h3 := sum_biUnion_le_sum (X := X) U (wgt G W)
    have h4 := Finset.sum_le_sum fun x hx => (hU x hx).wt
    omega

/-- Every witnessed arc has a witness set. -/
theorem Wit.tree {c : ℕ} {v w : V} (h : Wit G W c v w) : ∃ U, Tree G W U v w c := by
  induction h with
  | @base v w hv hw hvw h4 h6 =>
    refine ⟨{v}, by simpa using hv, by simp, ?_, ?_, ?_, by omega, ?_⟩
    · intro u hu; rw [Finset.mem_singleton] at hu; subst hu; exact ⟨0, .root (by simp)⟩
    · intro u hu; rw [Finset.mem_singleton] at hu; subst hu; exact h4
    · intro u hu huv; rw [Finset.mem_singleton] at hu; exact absurd hu huv
    · have : ({w} : Finset V).card ≤ dg G (core G W) v :=
        Finset.card_le_card (by simp [hw, hvw])
      rw [Finset.card_singleton] at this
      rw [Finset.sum_singleton]; unfold wgt dQ; omega
  | @three c v w y hv hw hvw h4 h7 h2 hyw hy ih =>
    obtain ⟨U, hU⟩ := ih
    obtain ⟨S, a1, a2, a3, a4, a5, a6, a7⟩ := glueW hv h4 {y} (fun _ => c) (by
      intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨hy.arc.2.2.1.symm, U, hU⟩)
    refine ⟨S, a1, a2, a4, a5, a6, ?_, ?_⟩
    · have : ({y} : Finset V).card ≤ ((nb G S v).filter (fun x => x ≠ w)).card :=
        Finset.card_le_card (by
          intro x hx
          have := a3 hx
          rw [Finset.mem_singleton] at hx; subst hx
          exact Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨this, hy.arc.2.2.1.symm⟩, hyw⟩)
      rw [Finset.card_singleton] at this; omega
    · rw [Finset.sum_singleton] at a7
      have : wgt G W v ≤ 2 := by unfold wgt; omega
      omega
  | @four c c' v w y z hv hw hvw h4 h8 h2 hyw hzw hyz hy hz ih ih' =>
    obtain ⟨U, hU⟩ := ih
    obtain ⟨U', hU'⟩ := ih'
    obtain ⟨S, a1, a2, a3, a4, a5, a6, a7⟩ := glueW hv h4 {y, z}
      (fun x => if x = y then c else c') (by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hy.arc.2.2.1.symm, U, by simpa using hU⟩
      · exact ⟨hz.arc.2.2.1.symm, U', by simpa [hyz.symm] using hU'⟩)
    refine ⟨S, a1, a2, a4, a5, a6, ?_, ?_⟩
    · have : ({y, z} : Finset V).card ≤ ((nb G S v).filter (fun x => x ≠ w)).card :=
        Finset.card_le_card (by
          intro x hx
          have := a3 hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨this, hy.arc.2.2.1.symm⟩, hyw⟩
          · exact Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨this, hz.arc.2.2.1.symm⟩, hzw⟩)
      rw [Finset.card_pair hyz] at this; omega
    · rw [Finset.sum_pair hyz] at a7
      simp only [hyz.symm, ite_true, ite_false] at a7
      have : wgt G W v ≤ 1 := by unfold wgt; omega
      omega

/-- No support subgraph (of any radius) has weight at most `4T + 4`. -/
def NoLight (G : SimpleGraph V) (W : Finset V) (T : ℕ) : Prop :=
  ∀ S r ρ, Support G W S r ρ → 4 * T + 4 < ∑ v ∈ S, wgt G W v

/-- **Lemma D**: at most `need(v)` arcs of cost `≤ T` enter `v`. -/
theorem NoLight.in_le {T : ℕ} (hT : 4 ≤ T) (hS : NoLight G W T) {v : V} (hv : v ∈ core G W)
    (hlow : dred G W v ≤ 4) :
    ((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card + 5 ≤
      dred G W v + dQ G W v := by
  by_contra hcon
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq
    (s := (nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v))
    (n := dred G W v + dQ G W v - 4) (by omega)
  have hXn : X ⊆ nb G (core G W) v := hX.trans (Finset.filter_subset _ _)
  obtain ⟨S, a1, a2, a3, a4, a5, a6, a7⟩ := glueW hv hlow X (fun _ => T) (by
    intro x hx
    obtain ⟨h1, c, hc, h2⟩ := Finset.mem_filter.mp (hX hx)
    obtain ⟨U, hU⟩ := h2.tree
    exact ⟨(mem_nb.mp h1).2, U, { hU with wt := hU.wt.trans hc }⟩)
  have h1 : X.card ≤ dg G S v :=
    Finset.card_le_card fun x hx => mem_nb.mpr ⟨a3 hx, (mem_nb.mp (hXn hx)).2⟩
  have h2 : X.card ≤ dQ G W v := Finset.card_le_card hXn
  have h3 : ∃ ρ, ∀ u ∈ S, ∃ i ≤ ρ, Within G S v i u := by
    choose! i hi using a4
    exact ⟨S.sup i, fun u hu => ⟨i u, Finset.le_sup hu, hi u hu⟩⟩
  obtain ⟨ρ, h3⟩ := h3
  have h4 := hS S v ρ ⟨a1, a2, h3, a5, fun u hu => by
    by_cases huv : u = v
    · subst huv; omega
    · exact a6 u hu huv, by omega⟩
  rw [Finset.sum_const, smul_eq_mul, hXc] at a7
  have h5 := dQ_le_dred (G := G) (W := W) v
  have h6 : dred G W v + dQ G W v - 4 ≤ 4 := by omega
  unfold wgt at a7
  have h7 : dred G W v + 1 - dQ G W v + (dred G W v + dQ G W v - 4) * T ≤ 4 * T + 4 := by
    obtain ⟨m, hm⟩ : ∃ m, m = dred G W v + dQ G W v - 4 := ⟨_, rfl⟩
    rw [← hm] at h6 ⊢
    interval_cases m <;> omega
  unfold wgt at h4
  omega

end ColourFormal

#print axioms ColourFormal.wgt
#print axioms ColourFormal.Wit
#print axioms ColourFormal.Tree
#print axioms ColourFormal.Wit.arc
#print axioms ColourFormal.sum_biUnion_le_sum
#print axioms ColourFormal.glueW
#print axioms ColourFormal.Wit.tree
#print axioms ColourFormal.NoLight
#print axioms ColourFormal.NoLight.in_le
