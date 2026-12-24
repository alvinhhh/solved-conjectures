import SlowValue

/-! The cost is an attained budget, and every claw separates cost from the minimum color sum. -/
namespace Slow
open Finset

private theorem crude {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    Budget G S (S.card * S.card) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rw [Budget]
    intro M hM hMn
    obtain ⟨v, hv⟩ := hMn
    have hvS : v ∈ S := hM hv
    refine ⟨{v}, (S \ {v}).card * (S \ {v}).card, singleton_subset_iff.2 hv,
      singleton_nonempty v, ?_, ?_, fun hlt => ih _ hlt _ rfl⟩
    · intro x hx y hy hxy
      rw [mem_singleton] at hx hy
      subst hx
      subst hy
      exact G.irrefl hxy
    · have h1 := card_le_card hM
      have h2 := card_sdiff_add_card_eq_card (singleton_subset_iff.2 hvS)
      rw [card_singleton] at h2
      rw [← h2] at h1 ⊢
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-- The cost is itself a feasible budget. -/
theorem attained {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    Budget G S (cost G S) := by
  have hne : {b | Budget G S b}.Nonempty := ⟨_, crude G S⟩
  exact Nat.sInf_mem hne

/-- A set with three vertices, or with an edge, has color sum at least three. -/
private theorem three_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) (h : 3 ≤ T.card ∨ ∃ a ∈ T, ∃ z ∈ T, G.Adj a z) :
    3 ≤ chromatic G T := by
  obtain ⟨f, ⟨hf, hpos⟩, hsum⟩ := optimal G T
  rw [← hsum]
  rcases h with h | ⟨a, ha, z, hz, haz⟩
  · have hs : (∑ x ∈ T, (f x - 1)) + T.card = ∑ x ∈ T, f x := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (hpos x hx)
    omega
  · have hsub : ({a, z} : Finset V) ⊆ T :=
      insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hz⟩
    have h1 := sum_sdiff (f := f) hsub
    rw [sum_pair haz.ne] at h1
    have h2 := hf a ha z hz haz
    have h3 := hpos a ha
    have h4 := hpos z hz
    omega

/-- A graph with a claw has a four-vertex set of color sum at most five and cost at least six. -/
theorem obstruction {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc : ¬ ClawFree G) :
    ∃ S : Finset V, S.card = 4 ∧ chromatic G S ≤ 5 ∧ 6 ≤ cost G S := by
  unfold ClawFree at hc
  push Not at hc
  obtain ⟨a, A, hA, hadj, hcard⟩ := hc
  have hcard3 : 3 ≤ A.card := hcard
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq hcard3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hB
  have hx : x ∈ A := hBA (by simp)
  have hy : y ∈ A := hBA (by simp)
  have hz : z ∈ A := hBA (by simp)
  have ax := hadj x hx
  have ay := hadj y hy
  have az := hadj z hz
  have ha : a ∉ ({x, y, z} : Finset V) := fun h => G.irrefl (hadj a (hBA h))
  refine ⟨insert a {x, y, z}, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem ha, hB]
  · have hcol : Coloring G (insert a {x, y, z}) (fun v => if v = a then 2 else 1) := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv h
        by_cases hua : u = a <;> by_cases hva : v = a
        · exact huv.ne (hua.trans hva.symm)
        · simp [hua, hva] at h
        · simp [hua, hva] at h
        · exact hA u (hBA (mem_of_mem_insert_of_ne hu hua))
            v (hBA (mem_of_mem_insert_of_ne hv hva)) huv
      · intro v _
        by_cases hva : v = a <;> simp [hva]
    have hle : chromatic G (insert a {x, y, z}) ≤
        ∑ v ∈ insert a {x, y, z}, (if v = a then 2 else 1) := Nat.sInf_le ⟨_, hcol, rfl⟩
    have hs : ∑ v ∈ ({x, y, z} : Finset V), (if v = a then 2 else 1) = 3 := by
      rw [← hB, card_eq_sum_ones]
      refine sum_congr rfl fun v hv => ite_eq_right ?_
      rintro rfl
      exact ha hv
    rw [sum_insert ha, hs, ite_eq_left rfl] at hle
    exact hle
  · have hb := attained G (insert a {x, y, z})
    rw [Budget] at hb
    have hM : ({a, x, y} : Finset V) ⊆ insert a {x, y, z} := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with h | h | h <;> simp [h]
    obtain ⟨I, c, hI, hIn, hfree, hbud, hrec⟩ := hb {a, x, y} hM ⟨a, by simp⟩
    have hMc : ({a, x, y} : Finset V).card = 3 :=
      card_eq_three.2 ⟨a, x, y, ax.ne, ay.ne, hxy, rfl⟩
    have hlt : (insert a {x, y, z} \ I).card < (insert a {x, y, z} : Finset V).card := by
      have h1 := card_sdiff_add_card_eq_card (hI.trans hM)
      have h2 := hIn.card_pos
      omega
    have hlow := budget_lower G _ c (hrec hlt)
    have hzI : z ∉ I := by
      intro h
      have h' := hI h
      simp only [mem_insert, mem_singleton] at h'
      rcases h' with h' | h' | h'
      · exact az.ne h'.symm
      · exact hxz h'.symm
      · exact hyz h'.symm
    have h3 : 3 ≤ chromatic G (insert a {x, y, z} \ I) := by
      apply three_le
      by_cases haI : a ∈ I
      · left
        rw [← hB]
        refine card_le_card fun v hv => mem_sdiff.2 ⟨mem_insert_of_mem hv, fun hvI => ?_⟩
        exact hfree a haI v hvI (hadj v (hBA hv))
      · right
        exact ⟨a, mem_sdiff.2 ⟨mem_insert_self _ _, haI⟩, z,
          mem_sdiff.2 ⟨by simp, hzI⟩, az⟩
    omega

end Slow

#print axioms Slow.attained
#print axioms Slow.obstruction
