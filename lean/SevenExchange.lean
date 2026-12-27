import SevenFull

/-! Swapping two residual labels with unequal weights changes both potentials strictly. -/
namespace SevenCoupons
noncomputable section
open Finset

theorem insert_cost (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x)
    (V : Value) (he : V ∅ = 0) (s : Region) (hs : s ⊆ rest x)
    (i : Point) (hm : i ∈ rest x) (hn : i ∉ s) :
    loss p V (insert i s) =
      p x * V (insert i s) + (p (label x i) * (V (insert i s) - V s) +
      ∑ a ∈ s, p (label x a) * (V (insert i s) - V (insert i (s.erase a)))) := by
  rw [partition_loss p hp x hi V he _ (insert_subset hm hs),sum_insert hn,
    erase_insert hn]
  refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl ?_))
  intro a ha
  have hne : a ≠ i := fun h => hn (h ▸ ha)
  have hset : (insert i s).erase a = insert i (s.erase a) := by
    ext j
    by_cases e : j = i
    · subst j
      simp [Ne.symm hne]
    · simp [e]
  rw [hset]

theorem strict_swap (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x)
    (hw : ∀ a ∈ rest x, 0 < p (label x a))
    (i j : Point) (h₁ : i ∈ rest x) (h₂ : j ∈ rest x)
    (hw' : p (label x i) < p (label x j))
    (s : Region) (hs : s ⊆ rest x) (hn : i ∉ s) (hn' : j ∉ s)
    (V : Value) (he : V ∅ = 0)
    (hm : V s ≤ V (insert j s))
    (hc : loss p V (insert j s) ≤ loss p V (insert i s))
    (hb : s = ∅ → V s < V (insert j s) ∨
      loss p V (insert j s) < loss p V (insert i s))
    (hsub : ∀ a ∈ s, V (insert j (s.erase a)) < V (insert i (s.erase a))) :
    V (insert j s) < V (insert i s) := by
  by_contra! hle
  have hf := mul_le_mul_of_nonneg_left hle (hp.nonneg x)
  have hq : p (label x i) * (V (insert i s) - V s) ≤
      p (label x i) * (V (insert j s) - V s) :=
    mul_le_mul_of_nonneg_left (by linarith) (hp.nonneg _)
  have hr := mul_le_mul_of_nonneg_right hw'.le (sub_nonneg.mpr hm)
  rcases s.eq_empty_or_nonempty with e|e
  · have hd := hb e
    rw [insert_cost p hp x hi V he s hs i h₁ hn,
      insert_cost p hp x hi V he s hs j h₂ hn'] at hc
    rcases hd with hg|hg
    · have hu := mul_lt_mul_of_pos_right hw' (sub_pos.mpr hg)
      rw [e,sum_empty,sum_empty] at hc
      rw [e] at hf hq hu
      linarith
    · rw [insert_cost p hp x hi V he s hs i h₁ hn,
        insert_cost p hp x hi V he s hs j h₂ hn',e,sum_empty,sum_empty] at hg
      rw [e] at hf hq hr
      linarith
  · have hd : (∑ a ∈ s, p (label x a) * (V (insert i s) - V (insert i (s.erase a)))) <
        ∑ a ∈ s, p (label x a) * (V (insert j s) - V (insert j (s.erase a))) := by
      apply sum_lt_sum_of_nonempty e
      intro a ha
      exact mul_lt_mul_of_pos_left (by linarith [hsub a ha]) (hw a (hs ha))
    rw [insert_cost p hp x hi V he s hs i h₁ hn,
      insert_cost p hp x hi V he s hs j h₂ hn'] at hc
    linarith

theorem ordered_labels (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (x : Triple) (hi : Isolated p x) (hw : ∀ a ∈ rest x, 0 < p (label x a))
    (i j : Point) (h₁ : i ∈ rest x) (h₂ : j ∈ rest x)
    (hw' : p (label x i) < p (label x j))
    (s : Region) (hs : s ⊆ rest x) (hn : i ∉ s) (hn' : j ∉ s) :
    R (insert j s) < R (insert i s) ∧ G (insert j s) < G (insert i s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he (a : Point) : loss p R (insert a s) = 1 := by
      rw [h.recurs,indicator_one _ (insert_nonempty _ _).ne_empty]
    have ht (a : Point) (ha : a ∈ s) :=
      ih (s.erase a) (erase_ssubset ha) ((erase_subset _ _).trans hs)
        (fun e => hn (mem_erase.mp e).2) (fun e => hn' (mem_erase.mp e).2)
    have hr : R (insert j s) < R (insert i s) := by
      apply strict_swap p h.valid x hi hw i j h₁ h₂ hw' s hs hn hn' R h.empty
        (clock_mono p R h (subset_insert _ _)) (by rw [he,he])
      · intro h0
        left
        have ht' := he j
        rw [loss] at ht'
        rw [h0,h.empty]
        rw [h0] at ht'
        have hc : 0 ≤ transit p R (insert j ∅) :=
          avg_pos _ _ h.valid.nonneg fun _ => clock_nonneg p R h _
        linarith
      · intro a ha
        exact (ht a ha).1
    refine ⟨hr,?_⟩
    have hd : loss p G (insert j s) < loss p G (insert i s) := by rw [g.recurs,g.recurs]; exact hr
    exact strict_swap p h.valid x hi hw i j h₁ h₂ hw' s hs hn hn' G g.empty
      (second_mono p R G h g (subset_insert _ _)) hd.le (fun _ => Or.inr hd)
      (fun a ha => (ht a ha).2)

end
end SevenCoupons
