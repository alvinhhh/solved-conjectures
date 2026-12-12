import AffineDefs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

open Cardinal Submodule
universe u
namespace AffineTiles

variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]

private def cubic (v : Fin 3 → E) (t : K) : E :=
  t • v 0 + t^2 • v 1 + t^3 • v 2

/-- Three divided differences recover the three directions of the twisted cubic.
Only differences of distinct parameters are cancelled, in any characteristic. -/
private lemma cubic_directions {v : Fin 3 → E} (P : Submodule K E) (a : E)
    (t : Fin 4 → K) (ht : Function.Injective t) (h : ∀ n, cubic v (t n) - a ∈ P) :
    span K (Set.range v) ≤ P := by
  have first (n : Fin 4) (hn : n ≠ 0) :
      v 0 + (t n + t 0) • v 1 +
        (t n ^ 2 + t n * t 0 + t 0 ^ 2) • v 2 ∈ P := by
    apply (P.smul_mem_iff (sub_ne_zero.mpr (ht.ne hn))).mp
    convert P.sub_mem (h n) (h 0) using 1
    unfold cubic
    module
  have second (n : Fin 4) (hn : n ≠ 0) (hn' : n ≠ 1) :
      v 1 + (t n + t 1 + t 0) • v 2 ∈ P := by
    apply (P.smul_mem_iff (sub_ne_zero.mpr (ht.ne hn'))).mp
    convert P.sub_mem (first n hn) (first 1 (by decide)) using 1
    module
  have h2 : v 2 ∈ P := by
    apply (P.smul_mem_iff (sub_ne_zero.mpr (ht.ne (show 3 ≠ 2 by decide)))).mp
    convert P.sub_mem (second 3 (by decide) (by decide)) (second 2 (by decide) (by decide)) using 1
    module
  have h1 : v 1 ∈ P :=
    (P.add_mem_iff_left (P.smul_mem _ h2)).mp (second 2 (by decide) (by decide))
  have h0 : v 0 ∈ P :=
    (P.add_mem_iff_left (P.smul_mem _ h1)).mp
      ((P.add_mem_iff_left (P.smul_mem _ h2)).mp (first 1 (by decide)))
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma triple_card_lt {X Y : Type u} [Infinite Y] (h : #X < #Y) :
    #(X × X × X) < #Y := by
  simp only [mk_prod, lift_id]
  exact mul_lt_of_lt (aleph0_le_mk Y) h (mul_lt_of_lt (aleph0_le_mk Y) h h)

private lemma independent_not_in_plane {v : Fin 3 → E} (hv : LinearIndependent K v)
    (x y : E) : ¬ span K (Set.range v) ≤ span K ({x, y} : Set E) := by
  intro h
  have hle := (Submodule.rank_mono h).trans (rank_span_le _)
  rw [rank_span hv] at hle
  have hr : #(Set.range v) = 3 := by
    simpa using mk_range_eq_of_injective hv.injective
  have hpair : #({x, y} : Set E) ≤ 2 := by
    apply mk_insert_le.trans
    rw [mk_singleton, one_add_one_eq_two]
  rw [hr] at hle
  exact (by norm_num : ¬ (3 : Cardinal.{u}) ≤ 2) (hle.trans hpair)

/-- In an infinite vector space of rank at least three, fewer than `#E` points
cannot cover the space by their affine triples. -/
theorem hasRoom [Infinite E] (hd : 3 ≤ Module.rank K E) : HasRoom K E := by
  intro A hA
  have hT := triple_card_lt hA
  by_contra h
  rcases lt_or_ge #K #E with hK | hK
  · -- Count all linear combinations, even those whose coefficients do not sum to one.
    let f : (A × A × A) × (K × K × K) → E := fun ((a, b, c), (i, j, k)) =>
      i • (a : E) + j • (b : E) + k • (c : E)
    have hs : Function.Surjective f := by
      intro z
      by_contra hz
      refine h ⟨z, ?_⟩
      intro a ha b hb c hc i j k _ he
      exact hz ⟨((⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), (i, j, k)), he.symm⟩
    apply (mk_le_of_surjective hs).not_gt
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt (aleph0_le_mk E) hT (triple_card_lt hK)
  · -- Assign each parameter a covering triple. One fiber must be infinite.
    have : Infinite K := aleph0_le_mk_iff.mp ((aleph0_le_mk E).trans hK)
    obtain ⟨v, hv⟩ := Module.le_rank_iff (R := K) (M := E) (n := 3) |>.mp (by simpa using hd)
    let P : A × A × A → Submodule K E := fun (a, b, c) =>
      span K ({(a : E) - c, (b : E) - c} : Set E)
    have hits (t : K) : ∃ p : A × A × A, cubic v t - p.2.2.val ∈ P p := by
      by_contra ht
      refine h ⟨cubic v t, ?_⟩
      intro a ha b hb c hc i j k hsum he
      apply ht
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), ?_⟩
      change cubic v t - c ∈ span K ({a - c, b - c} : Set E)
      rw [he, show i • a + j • b + k • c - c = i • (a - c) + j • (b - c) by
        conv_lhs => rhs; rw [← one_smul K c, ← hsum]
        module]
      exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
    choose f hf using hits
    obtain ⟨p, hp⟩ := exists_infinite_fiber f (hT.trans_le hK)
    let e := Infinite.natEmbedding (f ⁻¹' {p})
    apply independent_not_in_plane hv (p.1.val - p.2.2.val) (p.2.1.val - p.2.2.val)
    refine cubic_directions (P p) p.2.2.val (fun n => (e n.val).val)
      (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)) ?_
    intro n
    have he : f (e n.val).val = p := (e n.val).property
    simpa only [he] using hf (e n.val).val

end AffineTiles
