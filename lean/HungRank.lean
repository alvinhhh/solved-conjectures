import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {n i : ℕ}

theorem rank_le_iff (x : Fin n → ℝ) (hi : 1 ≤ i) (hn : i ≤ n) (t : ℝ) :
    rankVal x i ≤ t ↔ i ≤ (Finset.univ.filter fun j => x j ≤ t).card := by
  let below := fun u : ℝ => Finset.univ.filter fun j => x j ≤ u
  let candidates := Finset.univ.filter fun j => i ≤ (below (x j)).card
  have hne : candidates.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x
      ⟨⟨0, hi.trans hn⟩, Finset.mem_univ _⟩
    have hall : below (x k) = Finset.univ :=
      Finset.filter_eq_self.mpr hk
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [hall, Finset.card_univ, Fintype.card_fin]
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image candidates x hne
  have hleast : IsLeast {u : ℝ | i ≤ (below u).card} (x j) := by
    refine ⟨(Finset.mem_filter.mp hj).2, ?_⟩
    intro u hu
    change i ≤ (below u).card at hu
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (below u) x
      (Finset.card_pos.mp (hi.trans hu))
    refine le_trans (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
      (Finset.mem_filter.mp hk).2
    exact hu.trans (Finset.card_le_card fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax l hl⟩)
  have hr : rankVal x i = x j := hleast.csInf_eq
  rw [hr]
  have hjcount : i ≤ (below (x j)).card := hleast.1
  refine ⟨fun h => hjcount.trans (Finset.card_le_card ?_), fun h => hleast.2 h⟩
  intro l hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans h⟩

theorem rank_measurable (hi : 1 ≤ i) (hn : i ≤ n) :
    Measurable (fun x : Fin n → ℝ => rankVal x i) := by
  apply measurable_of_Iic
  intro t
  have heq : (fun x : Fin n → ℝ => rankVal x i) ⁻¹' Iic t =
      ⋃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ⋂ j ∈ s, {x : Fin n → ℝ | x j ≤ t} := by
    ext x
    change rankVal x i ≤ t ↔ _
    rw [rank_le_iff x hi hn, Finset.le_card_iff_exists_subset_card, Set.mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hcard⟩
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
      exact Set.mem_iInter₂.mpr fun j hj => (Finset.mem_filter.mp (hs hj)).2
    · rintro ⟨s, hs, hx⟩
      refine ⟨s, ?_, (Finset.mem_powersetCard.mp hs).2⟩
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_iInter₂.mp hx j hj⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun s _ =>
    s.measurableSet_biInter fun j _ => measurableSet_le (measurable_pi_apply j) measurable_const

theorem rank_eq (x : Fin n → ℝ) (j : Fin n) (h : Function.Injective x)
    (hc : (Finset.univ.filter fun l => x l < x j).card + 1 = i) :
    rankVal x i = x j := by
  have hcount : (Finset.univ.filter fun l => x l ≤ x j).card = i := by
    have heq : (Finset.univ.filter fun l => x l ≤ x j) =
        insert j (Finset.univ.filter fun l => x l < x j) := by
      ext l
      simp [le_iff_eq_or_lt, h.eq_iff]
    have hj : j ∉ (Finset.univ.filter fun l => x l < x j) := by simp
    rw [heq, Finset.card_insert_of_notMem hj, hc]
  have hi : 1 ≤ i := by omega
  have hn : i ≤ n := by
    rw [← hcount]
    simpa using Finset.card_filter_le Finset.univ (fun l => x l ≤ x j)
  refine le_antisymm ((rank_le_iff x hi hn _).mpr hcount.ge) (le_of_not_gt fun hlt => ?_)
  have hself := (rank_le_iff x hi hn (rankVal x i)).mp le_rfl
  have hle : i ≤ (Finset.univ.filter fun l => x l < x j).card :=
    hself.trans (Finset.card_le_card fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hl).2 hlt⟩)
  omega

end HungSample
