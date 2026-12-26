import ChainSweepHeight
import ChainSweepSelector
import ChainSweepRank
import ChainSweepWidth

set_option autoImplicit false
set_option warningAsError true

namespace ChainSweep.Config
variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V] {F : Config k V}
variable {X A : Finset V} {wit : Finset V → V → Finset V} {n w : ℕ}

/-- Construct increasing prefixes one nonempty shell at a time. The next scale
is twice the nearest remaining distance, so the new ball must strictly grow. -/
theorem WidthInputs.shells (laws : F.WidthInputs wit) (core : F.Core n X A)
    (top : F.rank X ≤ n + 1)
    (ih : ∀ Y, F.rank Y ≤ n → F.WidthAtMost Y w) :
    F.WidthAtMost X (w + 2 * gridCost k + 2 * sphereCost k) := by
  classical
  obtain ⟨o, ho⟩ := core.tree.nonempty
  let Good := fun Q : Finset V =>
    F.Series wit X (sphereCost k) (w + 2 * gridCost k) Q ∧
      ∃ c, 32 * F.diameter A < c ∧ Q = F.ball X o c
  let P := X.powerset.filter Good
  have first : P.Nonempty := by
    have hR : 0 < 32 * F.diameter A := by linarith only [core.positive]
    obtain ⟨c, hlow, hhigh, cut⟩ := laws.sphere X o _ hR
    let S := F.ball X o c
    have sub : S ⊆ X := F.ball_sub X o c
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, ?_, c, hlow, rfl⟩⟩
    refine .step .start (Finset.empty_subset _) sub ?_ cut
    rw [Finset.sdiff_empty]
    refine laws.block hR (ball_diameter (F := F) (X := X) (o := o) hhigh (Finset.Subset.refl S)) ?_
    intro Y hy small
    exact ih Y (core.inner (hy.trans sub) (fun x hx y hy' => by
      linarith only [small x hx y hy']))
  obtain ⟨Q, hQ, maxQ⟩ := Finset.exists_max_image P Finset.card first
  have subQ : Q ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
  obtain ⟨prev, c, hc, hball⟩ := (show Good Q from (Finset.mem_filter.mp hQ).2)
  have done : X ⊆ Q := by
    intro v hv
    by_contra hmiss
    have ne : (X \ Q).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hv, hmiss⟩⟩
    obtain ⟨u, hu, near⟩ := Finset.exists_min_image (X \ Q) (F.d o) ne
    obtain ⟨ux, un⟩ := Finset.mem_sdiff.mp hu
    have lower : c ≤ F.d o u := by
      by_contra! h
      apply un
      rw [hball]
      exact mem_ball.mpr ⟨ux, h⟩
    let R := 2 * F.d o u
    have hR : 0 < R := by unfold R; linarith only [core.positive, hc, lower]
    have scale : 64 * F.diameter A ≤ R := by unfold R; linarith only [hc, lower]
    obtain ⟨r, rlo, rhi, cut⟩ := laws.sphere X o R hR
    have grow : c < r := by unfold R at rlo; linarith only [core.positive, hc, lower, rlo]
    let S := F.ball X o r
    have subS : S ⊆ X := F.ball_sub X o r
    have inc : Q ⊆ S := by
      rw [hball]
      intro x hx
      obtain ⟨hX, hd⟩ := mem_ball.mp hx
      exact mem_ball.mpr ⟨hX, hd.trans grow⟩
    have strict : Q ⊂ S := by
      refine ⟨inc, fun rev => un (rev (mem_ball.mpr ⟨ux, ?_⟩))⟩
      unfold R at rlo
      linarith only [lower, rlo, hc, core.positive]
    have extended : Good S := by
      refine ⟨.step prev inc subS ?_ cut, r, hc.trans grow, rfl⟩
      have sub : S \ Q ⊆ S := Finset.sdiff_subset
      refine laws.block hR (ball_diameter (F := F) (X := X) (o := o) rhi sub) ?_
      intro Y hy small
      have far : ∀ y ∈ Y, R ≤ 2 * F.d o y := by
        intro y hy'
        obtain ⟨ys, yn⟩ := Finset.mem_sdiff.mp (hy hy')
        have hd := near y (Finset.mem_sdiff.mpr ⟨subS ys, yn⟩)
        unfold R
        linarith only [hd]
      exact ih Y (core.outer top (hy.trans (sub.trans subS)) ho scale far small)
    exact (Finset.card_lt_card strict).not_ge
      (maxQ S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subS, extended⟩))
  rw [Finset.Subset.antisymm subQ done] at prev
  exact laws.serial X _ _ prev

theorem WidthInputs.of_rank (laws : F.WidthInputs wit) (n : ℕ) (X : Finset V)
    (bound : F.rank X ≤ n) : F.WidthAtMost X (4*k + increment k * n) := by
  induction n generalizing X with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact laws.sortable X (rank_zero_iff.mp (Nat.le_zero.mp bound))
  | succ n ih =>
    by_cases low : F.rank X ≤ n
    · exact (ih X low).weaken (by rw [Nat.mul_succ (increment k) n]; omega)
    obtain ⟨A, core⟩ := core_exists (lt_rank_iff.mp (lt_of_not_ge low))
    refine (laws.shells core bound ih).weaken ?_
    rw [Nat.mul_succ (increment k) n]
    unfold increment gridCost sphereCost
    omega

end ChainSweep.Config

#print axioms ChainSweep.Config.WidthInputs.shells
#print axioms ChainSweep.Config.WidthInputs.of_rank

/-! Polynomial chain width. The height and rank bounds are unconditional for
the encoded chain configurations. Only the last theorem needs WidthInputs. -/
namespace ChainSweep.Config

variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V]

theorem height_bound (F : Config k V) (hk : 2 ≤ k) (X : Finset V)
    {h : ℕ} (tree : F.Tree h X) : h < k ^ 2 + k.choose 2 := by
  by_contra! le
  exact no_tall_tree F.selector_criterion hk X (tree.truncate le)

theorem rank_bound (F : Config k V) (hk : 2 ≤ k) (X : Finset V) :
    F.rank X ≤ k ^ 2 + k.choose 2 :=
  rank_le_iff.mpr (no_tall_tree F.selector_criterion hk X)

theorem polynomial_width (F : Config k V) (hk : 2 ≤ k) (X : Finset V)
    {wit : Finset V → V → Finset V} (laws : F.WidthInputs wit) :
    F.WidthAtMost X (4*k + (6144*k^5 + 64*(k+1)^4) * (k^2 + k.choose 2)) :=
  laws.of_rank _ X (F.rank_bound hk X)

end ChainSweep.Config

#print axioms ChainSweep.Config.height_bound
#print axioms ChainSweep.Config.rank_bound
#print axioms ChainSweep.Config.polynomial_width
