import AffineDefs
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

open Cardinal
universe u
namespace AffineTiles
variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]
variable {U V : Set E} {a b c d : E}

private lemma internal (h : Packing K U V) (ha : a ∈ U) (hc : c ∈ U) (hd : d ∈ V)
    (hac : a ≠ c) {r s : K} (hr : r ≠ 1) :
    r • a + (1-r) • c ≠ s • a + (1-s) • d := by
  intro he
  have he' : (1-r) • c + (1-(1-r)) • d = (s-r) • a + (1-(s-r)) • d := by
    calc
      _ = (r • a + (1-r) • c) - r • a + r • d := by module
      _ = _ := by rw [he]; module
  exact hac.symm ((h.2 c hc d hd a ha d hd _ _ he').2.1 (sub_ne_zero.mpr hr.symm))

private lemma threeDependent (h : ¬ 3 ≤ Module.rank K E) (y z w : E) :
    ∃ i j k : K, i • y + j • z + k • w = 0 ∧ ¬ (i = 0 ∧ j = 0 ∧ k = 0) := by
  let f : Fin 3 → E := ![y,z,w]
  have hli : ¬ LinearIndependent K f := by
    intro hli
    apply h
    simpa using hli.cardinal_lift_le_rank
  obtain ⟨g, hg, p, hp⟩ := Fintype.not_linearIndependent_iff.mp hli
  rw [Fin.sum_univ_three] at hg
  refine ⟨g 0, g 1, g 2, hg, ?_⟩
  rintro ⟨h₀, h₁, h₂⟩
  fin_cases p <;> contradiction

private lemma parallel (h : Packing K U V) (hlow : ¬ 3 ≤ Module.rank K E)
    (ha : a ∈ U) (hb : b ∈ V) (hc : c ∈ U) (hd : d ∈ V) (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ t : K, c - d = t • (a - b) := by
  obtain ⟨i, j, k, he, hn⟩ := threeDependent hlow (a-b) (c-d) (b-d)
  have hk : k = 0 := by
    by_contra hk
    have he' : (k⁻¹*i) • a + (1-k⁻¹*i) • b =
        (-(k⁻¹*j)) • c + (1-(-(k⁻¹*j))) • d := by
      apply sub_eq_zero.mp
      calc
        _ = k⁻¹ • (i • (a-b) + j • (c-d) + k • (b-d)) +
              (1 - k⁻¹*k) • (b-d) := by module
        _ = 0 := by rw [he, smul_zero, inv_mul_cancel₀ hk, sub_self, zero_smul, add_zero]
    obtain ⟨-, u, v⟩ := h.2 a ha b hb c hc d hd _ _ he'
    by_cases hs : k⁻¹*i = 0
    · exact hbd (v (by rw [hs]; exact zero_ne_one))
    · exact hac (u hs)
  subst k
  simp only [zero_smul, add_zero] at he
  have hj : j ≠ 0 := by
    intro hj
    rw [hj, zero_smul, add_zero] at he
    have hab : a ≠ b := fun e ↦ Set.disjoint_left.mp h.1 ha (e.symm ▸ hb)
    exact hn ⟨(smul_eq_zero_iff_left (sub_ne_zero.mpr hab)).mp he, hj, rfl⟩
  refine ⟨-(j⁻¹*i), ?_⟩
  calc
    _ = j⁻¹ • (j • (c-d)) := (inv_smul_smul₀ hj _).symm
    _ = j⁻¹ • ((i • (a-b) + j • (c-d)) - i • (a-b)) := by module
    _ = _ := by rw [he, zero_sub, smul_neg, neg_smul, mul_smul]

theorem rank_ge_three (r : K) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hu : U.Nontrivial) (hv : V.Nontrivial) (h : Packing K U V)
    (hcovers : ∀ x : E, Covers K U V x) : 3 ≤ Module.rank K E := by
  obtain ⟨a, ha, c, hc, hac⟩ := hu
  obtain ⟨b, hb, d, hd, hbd⟩ := hv
  obtain ⟨e, hu, f, hf, s, he⟩ := hcovers (r • a + (1-r) • c)
  have hae : a ≠ e := by
    rintro rfl
    exact internal h ha hc hf hac hr1 he
  have hce : c ≠ e := by
    rintro rfl
    apply internal h hc ha hf hac.symm (r := 1-r) (s := s) (by simpa using hr0)
    rw [sub_sub_cancel, add_comm]
    exact he
  by_contra hlow
  obtain ⟨t, ht⟩ := parallel h hlow ha hb hc hd hac hbd
  obtain ⟨u, hu'⟩ := parallel h hlow ha hb hu hd hae hbd
  have hun : u ≠ 0 := by
    intro heq
    rw [heq, zero_smul, sub_eq_zero] at hu'
    exact Set.disjoint_left.mp h.1 hu (hu'.symm ▸ hd)
  have he' : u • c + (1-u) • d = t • e + (1-t) • d := by
    calc
      _ = u • (c-d) + d := by module
      _ = t • (e-d) + d := by rw [ht, hu', smul_comm]
      _ = _ := by module
  exact hce ((h.2 c hc d hd e hu d hd _ _ he').2.1 hun)

end AffineTiles
