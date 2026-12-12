import AffineExtension
import AffineLow
import AffinePartition
import AffineAvoidance
import AffineRecursion

open Cardinal
universe u
namespace AffineTiles
variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]

lemma third_scalar (hq : 2 < #K) : ∃ r : K, r ≠ 0 ∧ r ≠ 1 := by
  by_contra hn
  have hsub : (Set.univ : Set K) ⊆ {0, 1} := by
    intro x _
    by_cases hx : x = 0
    · exact .inl hx
    · exact .inr (Classical.byContradiction fun hx' ↦ hn ⟨x, hx, hx'⟩)
  have hle := (mk_le_mk_of_subset hsub).trans mk_insert_le
  rw [mk_univ, mk_singleton, one_add_one_eq_two] at hle
  exact hq.not_ge hle

theorem necessary_rank (hq : 2 < #K) {U V : Set E} (hu : U.Nontrivial) (hv : V.Nontrivial)
    (h : Factorization K U V) : 3 ≤ Module.rank K E := by
  obtain ⟨r, hr₀, hr₁⟩ := third_scalar hq
  obtain ⟨hp, hc⟩ := (factorization_iff hu.nonempty hv.nonempty).mp h
  exact rank_ge_three r hr₀ hr₁ hu hv hp hc

theorem infinite_classification [Infinite E] (hq : 2 < #K) :
    (∃ U V : Set E, U.Nontrivial ∧ V.Nontrivial ∧ Factorization K U V) ↔
      3 ≤ Module.rank K E := by
  constructor
  · rintro ⟨U, V, hu, hv, h⟩
    exact necessary_rank hq hu hv h
  · intro hdim
    obtain ⟨r, hr₀, hr₁⟩ := third_scalar hq
    have hr : HasRoom K E := hasRoom hdim
    have ext := canExtend hr r hr₀ hr₁
    obtain ⟨U, V, hu, hv, hp, hfin⟩ := seed hr ext
    obtain ⟨S, T, hus, hvt, hp', hc⟩ :=
      completePacking K ext U V hu.nonempty hv.nonempty hp hfin
    have hs := hu.mono hus
    have ht := hv.mono hvt
    exact ⟨S, T, hs, ht, (factorization_iff hs.nonempty ht.nonempty).mpr ⟨hp', hc⟩⟩

#print axioms necessary_rank
#print axioms infinite_classification
end AffineTiles
