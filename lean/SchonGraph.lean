import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RankKernel

open Module LinearMap
open Submodule hiding fst snd

variable {F U V : Type} [Field F]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem split_finrank (S : Submodule F (U × V)) :
    finrank F S = finrank F (S.map (fst F U V)) + finrank F (S.comap (inr F U V)) := by
  have h := ((fst F U V).domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq, map_comap_subtype,
    ker_fst, inf_comm, ← map_comap_eq] at h
  rw [← (equivMapOfInjective (inr F U V) inr_injective _).finrank_eq] at h
  exact h.symm

omit [FiniteDimensional F U] in
private theorem axis_le (C D : Set (U × F))
    (hforce : (∃ l : U →ₗ[F] F, ∀ x ∈ D, x.2 = l x.1) →
      ∃ l : U →ₗ[F] F, ∀ x ∈ C, x.2 = l x.1) :
    (span F C).comap (inr F U F) ≤ (span F D).comap (inr F U F) := by
  intro b hb
  change (0, b) ∈ span F D
  by_cases h : ((0, 1) : U × F) ∈ span F D
  · simpa using (span F D).smul_mem b h
  obtain ⟨g, hg, hg1⟩ := exists_extend_of_notMem (0 : (span F D) →ₗ[F] F) h 1
  have hgraph : ∀ x ∈ D, x.2 = (-(g.comp (inl F U F))) x.1 := by
    rintro ⟨u, a⟩ hx
    have hz : g (u, a) = 0 :=
      DFunLike.congr_fun hg (⟨(u, a), subset_span hx⟩ : span F D)
    have he : (u, a) = (u, 0) + a • ((0, 1) : U × F) := by simp
    rw [he, map_add, map_smul, hg1, smul_eq_mul, mul_one] at hz
    exact eq_neg_of_add_eq_zero_right hz
  obtain ⟨l, hl⟩ := hforce ⟨_, hgraph⟩
  have hker : span F C ≤ ker (snd F U F - l.comp (fst F U F)) := by
    apply span_le.mpr
    intro x hx
    exact mem_ker.mpr (sub_eq_zero.mpr (hl x hx))
  have hz : b - l 0 = 0 := mem_ker.mp (hker (show (0, b) ∈ span F C from hb))
  have hb0 : b = 0 := by simpa using hz
  rw [hb0]
  exact (span F D).zero_mem

theorem graph_compare (C D : Set ((U × V) × F)) (B B' : Set V) (T : U →ₗ[F] V)
    (hr : finrank F (span F B) ≤ finrank F (span F B'))
    (hC : ∀ x ∈ C, x.1.2 - T x.1.1 ∈ B)
    (hD0 : ∀ v ∈ B', ∃ b : F, ((0, v), b) ∈ D)
    (hD : ∀ u : U, ∃ (v : V) (b : F), ((u, v), b) ∈ D)
    (hforce : (∃ l : (U × V) →ₗ[F] F, ∀ x ∈ D, x.2 = l x.1) →
      ∃ l : (U × V) →ₗ[F] F, ∀ x ∈ C, x.2 = l x.1) :
    finrank F (span F C) ≤ finrank F (span F D) := by
  rw [split_finrank (span F C), split_finrank (span F D)]
  refine Nat.add_le_add ?_ (finrank_mono (axis_le C D hforce))
  let p := fst F (U × V) F
  rw [split_finrank ((span F C).map p), split_finrank ((span F D).map p)]
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    intro u _
    obtain ⟨v, b, hb⟩ := hD u
    exact ⟨(u, v), ⟨((u, v), b), subset_span hb, rfl⟩, rfl⟩
  · refine le_trans (Submodule.finrank_mono ?_) (le_trans hr (Submodule.finrank_mono ?_))
    · let q := snd F U V - T.comp (fst F U V)
      have hq : span F C ≤ (span F B).comap (q.comp p) := by
        apply span_le.mpr
        intro x hx
        exact mem_comap.mpr (subset_span (hC x hx))
      intro v hv
      obtain ⟨x, hx, he⟩ := mem_comap.mp hv
      have hmem : q (p x) ∈ span F B := mem_comap.mp (hq hx)
      rw [he] at hmem
      change v - T 0 ∈ span F B at hmem
      simpa using hmem
    · apply span_le.mpr
      intro v hv
      obtain ⟨b, hb⟩ := hD0 v hv
      exact ⟨((0, v), b), subset_span hb, rfl⟩

end RankKernel
