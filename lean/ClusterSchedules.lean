import ClusterStrategy

noncomputable section
namespace MovingCenters

variable {X : Type*} [DecidableEq X] {D : Dist X} {k q t : ℕ}
  {N O L : Finset X} {F : X → Finset X}

/-- Each surviving leader has a full batch, disjoint from the other batches. -/
private structure Intact (D : Dist X) (q : ℕ) (N L : Finset X) (F : X → Finset X) : Prop where
  leaders : L ⊆ N
  companions : ∀ x ∈ L, F x ⊆ N \ L ∧ (F x).card = q
  pairs : ∀ x ∈ L, ∀ z ∈ L, x ≠ z → Disjoint (F x) (F z) ∧
    ((∀ i ∈ F x, D.d x i ≤ D.d x z) ∨ (∀ i ∈ F z, D.d z i ≤ D.d z x))

private theorem Intact.arrive (h : Intact D q N L F) (a : X) :
    Intact D q (insert a N) L F := by
  refine ⟨fun _ hx => Finset.mem_insert_of_mem (h.leaders hx), ?_, h.pairs⟩
  intro x hx
  refine ⟨?_, (h.companions x hx).2⟩
  intro i hi
  obtain ⟨hiN, hiL⟩ := Finset.mem_sdiff.mp ((h.companions x hx).1 hi)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hiN, hiL⟩

private theorem Intact.depart {a : X} (h : Intact D q (insert a N) L F) :
    ∃ L' : Finset X, L' ⊆ L ∧ (L \ L').card ≤ 1 ∧ Intact D q N L' F := by
  let S := L.filter (fun x => x ≠ a ∧ a ∉ F x)
  have sub : S ⊆ L := Finset.filter_subset _ _
  have spoiled : ∀ x ∈ L \ S, a ∈ insert x (F x) := by
    intro x hx
    obtain ⟨hxL, hxS⟩ := Finset.mem_sdiff.mp hx
    by_cases hxa : x = a
    · exact Finset.mem_insert.mpr (.inl hxa.symm)
    exact Finset.mem_insert_of_mem (by
      by_contra hf
      exact hxS (Finset.mem_filter.mpr ⟨hxL, hxa, hf⟩))
  have few : (L \ S).card ≤ 1 := by
    by_contra! hm
    obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hm
    have hxL := (Finset.mem_sdiff.mp hx).1
    have hzL := (Finset.mem_sdiff.mp hz).1
    rcases Finset.mem_insert.mp (spoiled x hx) with rfl | hax <;>
      rcases Finset.mem_insert.mp (spoiled z hz) with rfl | haz
    · exact hxz rfl
    · exact (Finset.mem_sdiff.mp ((h.companions z hzL).1 haz)).2 hxL
    · exact (Finset.mem_sdiff.mp ((h.companions x hxL).1 hax)).2 hzL
    · exact Finset.disjoint_left.mp (h.pairs x hxL z hzL hxz).1 hax haz
  refine ⟨S, sub, few, ?_, ?_, fun x hx z hz => h.pairs x (sub hx) z (sub hz)⟩
  · intro x hx
    exact (Finset.mem_insert.mp (h.leaders (sub hx))).resolve_left (Finset.mem_filter.mp hx).2.1
  · intro x hx
    refine ⟨?_, (h.companions x (sub hx)).2⟩
    intro i hi
    obtain ⟨hiN, hiL⟩ := Finset.mem_sdiff.mp ((h.companions x (sub hx)).1 hi)
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp hiN).resolve_left ?_, fun hiS => hiL (sub hiS)⟩
    intro he
    exact (Finset.mem_filter.mp hx).2.2 (he ▸ hi)

/-- Across an insertion, additions to the retained set come from new agents,
and removals come from new omissions. Read backwards this also handles deletion. -/
private theorem retained_changes {N' O' : Finset X}
    (hn : N ⊆ N') (ho : O ⊆ O') (hnc : N'.card ≤ N.card + 1)
    (hoc : O'.card ≤ O.card + 1) :
    Cost (N \ O) (N' \ O') ≤ 1 ∧ Cost (N' \ O') (N \ O) ≤ 1 := by
  constructor
  · apply le_trans (b := (N' \ N).card) (Finset.card_le_card ?_)
    · rw [Finset.card_sdiff_of_subset hn]
      omega
    intro x hx
    obtain ⟨hx', hx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hn', ho'⟩ := Finset.mem_sdiff.mp hx'
    exact Finset.mem_sdiff.mpr ⟨hn', fun h => hx (Finset.mem_sdiff.mpr ⟨h, fun g => ho' (ho g)⟩)⟩
  · apply le_trans (b := (O' \ O).card) (Finset.card_le_card ?_)
    · rw [Finset.card_sdiff_of_subset ho]
      omega
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hnx, hox⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨?_, hox⟩
    by_contra h
    exact hx' (Finset.mem_sdiff.mpr ⟨hn hnx, h⟩)

/-- A fixed quota and a supply of intact leaders suffice. The omitted set
can be any subset of those leaders of the required size. -/
private def omissions (D : Dist X) (k t q : ℕ) (N O : Finset X) : Prop :=
  ∃ n i j : ℕ, ∃ L : Finset X, ∃ F : X → Finset X,
    q = baseQuota n k ∧ i + j = t ∧ t ≤ 2 * period k ∧ N.card + j = n + i ∧
    Intact D q N L F ∧ batches n k - j ≤ L.card ∧ O ⊆ L ∧ O.card = N.card - k * q

private theorem omissions_start (D : Dist X) (hk : 12 ≤ k) (N : Finset X) :
    ∃ q O, omissions D k 0 q N O := by
  obtain ⟨L, F, hL, hc, hF, hp⟩ := choose_leaders D N _ _ (batch_feasible hk N.card)
  have enough : N.card - k * baseQuota N.card k ≤ L.card := by
    rw [hc]
    unfold batches
    omega
  obtain ⟨O, ho, hsize⟩ := Finset.exists_subset_card_eq enough
  exact ⟨_, O, N.card, 0, 0, L, F, rfl, rfl, Nat.zero_le _, rfl, ⟨hL, hF, hp⟩,
    by omega, ho, hsize⟩

private theorem omissions_valid (hk : 12 ≤ k) (h : omissions D k t q N O) :
    0 < q ∧ (N \ O).card ≤ k * q ∧ q ≤ liveQuota N.card k ∧
    (O.Nonempty → q < liveQuota N.card k) ∧
    ∀ x ∈ O, ∀ z ∈ O, x ≠ z → ∃ w ∈ ({x,z} : Finset X),
      ∃ G : Finset X, G ⊆ N \ O ∧ q ≤ G.card ∧ ∀ i ∈ G, D.d w i ≤ D.d x z := by
  obtain ⟨n, i, j, L, F, rfl, ht, ht', hn, hF, _, ho, hs⟩ := h
  have hsub : ∀ x ∈ L, F x ⊆ N \ O := by
    intro x hx y hy
    obtain ⟨hyN, hyL⟩ := Finset.mem_sdiff.mp ((hF.companions x hx).1 hy)
    exact Finset.mem_sdiff.mpr ⟨hyN, fun hyO => hyL (ho hyO)⟩
  refine ⟨le_max_left 1 _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (ho.trans hF.leaders), hs]
    omega
  · unfold baseQuota liveQuota quota
    exact max_le_max le_rfl (Nat.div_le_div_right (by omega))
  · intro he
    have hpos := Finset.card_pos.mpr he
    have hb := update_bounds hk (show i + j ≤ 2 * period k by omega) hn (by omega)
    exact (hb.2.2.2 (by omega)).trans_le (le_max_right _ _)
  · intro x hx z hz hxz
    rcases (hF.pairs x (ho hx) z (ho hz) hxz).2 with hnear | hnear
    · exact ⟨x, by simp, F x, hsub x (ho hx), (hF.companions x (ho hx)).2.ge, hnear⟩
    · rw [D.symm z x] at hnear
      exact ⟨z, by simp, F z, hsub z (ho hz), (hF.companions z (ho hz)).2.ge, hnear⟩

private theorem omissions_insert (hk : 12 ≤ k) (h : omissions D k t q N O)
    (ht : t < 2 * period k) {a : X} (ha : a ∉ N) :
    ∃ O', omissions D k (t+1) q (insert a N) O' ∧
      Cost (N \ O) (insert a N \ O') ≤ 1 ∧ Cost (insert a N \ O') (N \ O) ≤ 1 := by
  obtain ⟨n, i, j, L, F, rfl, ht', _, hn, hF, hl, ho, hs⟩ := h
  have hc := Finset.card_insert_of_notMem ha
  have ht'' : i + 1 + j ≤ 2 * period k := by omega
  have hn' : (insert a N).card + j = n + (i + 1) := by omega
  have hb := (update_bounds hk ht'' hn' (by omega)).2.2.1
  obtain ⟨O', hsub, ho', hs'⟩ := Finset.exists_subsuperset_card_eq ho
    (show O.card ≤ (insert a N).card - k * baseQuota n k by omega) (hb.trans hl)
  exact ⟨O', ⟨n, i + 1, j, L, F, rfl, by omega, by omega, hn', hF.arrive a, hl, ho', hs'⟩,
    retained_changes (Finset.subset_insert a N) hsub hc.le (by omega)⟩

private theorem omissions_delete {a : X} (h : omissions D k t q (insert a N) O)
    (ht : t < 2 * period k) (ha : a ∉ N) :
    ∃ O', omissions D k (t+1) q N O' ∧
      Cost (insert a N \ O) (N \ O') ≤ 1 ∧ Cost (N \ O') (insert a N \ O) ≤ 1 := by
  obtain ⟨n, i, j, L, F, rfl, ht', _, hn, hF, hl, ho, hs⟩ := h
  obtain ⟨L', hsub, hfew, hF'⟩ := hF.depart
  have hc := Finset.card_insert_of_notMem ha
  have hL := Finset.card_sdiff_of_subset hsub
  have hp : O \ L' ⊆ L \ L' := by
    intro x hx
    obtain ⟨hxO, hxL⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨ho hxO, hxL⟩
  have hdrop := (Finset.card_le_card hp).trans hfew
  have hcount := Finset.card_sdiff_add_card_inter O L'
  have enough : N.card - k * baseQuota n k ≤ (O ∩ L').card := by omega
  obtain ⟨O', ho', hs'⟩ := Finset.exists_subset_card_eq enough
  refine ⟨O', ⟨n, i, j + 1, L', F, rfl, by omega, by omega, by omega, hF', by omega,
    ho'.trans Finset.inter_subset_right, hs'⟩, ?_⟩
  exact (retained_changes (Finset.subset_insert a N) (ho'.trans Finset.inter_subset_left)
    hc.le (by omega)).symm

theorem online_omissions {X : Type*} [DecidableEq X] (D : Dist X) {k : ℕ} (hk : 12 ≤ k) :
    Nonempty (OmissionRule D k) := by
  refine ⟨⟨omissions D k, omissions_start D hk, fun h => omissions_valid hk h, ?_⟩⟩
  intro t q N O N' h ht change
  rcases change with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact omissions_insert hk h ht ha
  · exact omissions_delete h ht ha

#print axioms online_omissions

end MovingCenters
end

noncomputable section
namespace MovingCenters

private theorem plan_cost_triangle {X : Type*} [DecidableEq X] (A B C : Finset X) :
    Cost A C ≤ Cost A B + Cost B C := by
  unfold Cost
  calc
    (C \ A).card ≤ ((B \ A) ∪ (C \ B)).card := Finset.card_le_card (by
      intro x hx
      obtain ⟨hxC, hxA⟩ := Finset.mem_sdiff.mp hx
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxC, hxB⟩))
    _ ≤ (B \ A).card + (C \ B).card := Finset.card_union_le _ _

private theorem plan_nested_change {X : Type*} [DecidableEq X] {A B : Finset X}
    (hBA : B ⊆ A) (hc : Cost B A ≤ 1) : A = B ∨ Change A B := by
  by_cases hne : (A \ B).Nonempty
  · have hcard : (A \ B).card = 1 := by
      have hpos := Finset.card_pos.mpr hne
      unfold Cost at hc
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hxmem : x ∈ A \ B := by rw [hx]; simp
    obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hxmem
    right
    right
    refine ⟨x, hxB, ?_⟩
    apply Finset.Subset.antisymm
    · intro y hy
      by_cases hyB : y ∈ B
      · exact Finset.mem_insert_of_mem hyB
      · have hyx : y = x := by
          have hm := Finset.mem_sdiff.mpr ⟨hy, hyB⟩
          rw [hx] at hm
          exact Finset.mem_singleton.mp hm
        exact Finset.mem_insert.mpr (.inl hyx)
    · exact Finset.insert_subset hxA hBA
  · left
    apply Finset.Subset.antisymm
    · intro x hx
      by_contra hxB
      exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxB⟩⟩
    · exact hBA

private theorem plan_change_symm {X : Type*} [DecidableEq X] {A B : Finset X}
    (h : A = B ∨ Change A B) : B = A ∨ Change B A := by
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr h.symm

private theorem plan_fixed_step {X : Type*} [DecidableEq X] {D : Dist X}
    {M : Set X} {k q : ℕ} (F : FixedRule D M k) {A B C : Finset X}
    (h : F.live q A C) (hab : A = B ∨ Change A B) (hcap : B.card ≤ k * q) :
    ∃ C', F.live q B C' ∧ Cost C C' ≤ 1 := by
  rcases hab with rfl | hab
  · exact ⟨C, h, by simp [Cost]⟩
  · exact F.move h hab hcap

theorem online_plan {X : Type*} [DecidableEq X] {D : Dist X} {M : Set X} {k : ℕ}
    (F : FixedRule D M k) (O : OmissionRule D k) : Nonempty (ShortRule D M k) := by
  refine ⟨{
    live := fun t N C => ∃ q O', O.live t q N O' ∧ F.live q (N \ O') C
    start := ?_
    valid := ?_
    move := ?_
  }⟩
  · intro N
    obtain ⟨q, O', ho⟩ := O.start N
    obtain ⟨C, hc⟩ := F.start q (O.valid ho).1 (N \ O') (O.valid ho).2.1
    exact ⟨C, q, O', ho, hc⟩
  · rintro t N C ⟨q, O', ho, hc⟩
    obtain ⟨hlegal, hcover⟩ := F.valid hc
    obtain ⟨_, _, hq, hstrict, hpairs⟩ := O.valid ho
    refine ⟨hlegal, ?_⟩
    intro T hT
    have h := omit_cover (hcover T hT) (by norm_num : (0 : ℝ) ≤ 21) hq hstrict hpairs
    convert h using 1; norm_num
  · rintro t N C N' ⟨q, O', ho, hc⟩ ht hchange
    obtain ⟨O'', ho', hforward, hbackward⟩ := O.move ho ht hchange
    let A := N \ O'
    let B := N' \ O''
    let I := A ∩ B
    have hIcap : I.card ≤ k * q :=
      (Finset.card_le_card Finset.inter_subset_left).trans (O.valid ho).2.1
    have hAI : Cost I A ≤ 1 := by
      have heq : A \ I = A \ B := by
        ext x
        simp only [I, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      simpa only [Cost, heq, A, B] using hbackward
    have hBI : Cost I B ≤ 1 := by
      have heq : B \ I = B \ A := by
        ext x
        simp only [I, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      simpa only [Cost, heq, A, B] using hforward
    obtain ⟨C₁, hc₁, hcost₁⟩ := plan_fixed_step F hc
      (plan_nested_change Finset.inter_subset_left hAI) hIcap
    obtain ⟨C₂, hc₂, hcost₂⟩ := plan_fixed_step F hc₁
      (plan_change_symm (plan_nested_change Finset.inter_subset_right hBI))
      (O.valid ho').2.1
    exact ⟨C₂, ⟨q, O'', ho', hc₂⟩,
      (plan_cost_triangle C C₁ C₂).trans (by omega)⟩

private theorem plan_live_capacity {k : ℕ} (hk : 0 < k) (n : ℕ) :
    n ≤ k * liveQuota n k := by
  have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self ((n + k - 1) / k))
  rw [Nat.succ_mul, Nat.mul_comm _ k] at h
  have hq : n ≤ k * quota n k := by unfold quota; omega
  exact hq.trans (Nat.mul_le_mul_left k (le_max_right _ _))

theorem online_small {X : Type*} [DecidableEq X] {D : Dist X} {M : Set X} {k : ℕ}
    (hk : 0 < k) (hsmall : k < 12) (F : FixedRule D M k) :
    Nonempty (WinningRule D M k) := by
  refine ⟨{
    live := fun N C => F.live (liveQuota N.card k) N C
    start := ?_
    valid := ?_
    move := ?_
  }⟩
  · intro N
    exact F.start _ (by exact le_max_left 1 _) N (plan_live_capacity hk N.card)
  · intro N C hc
    obtain ⟨hlegal, hcover⟩ := F.valid hc
    refine ⟨hlegal, ?_⟩
    intro T hT y hy R hR S hS hcard hball
    obtain ⟨c, hcC, hdist⟩ := hcover T hT y hy R hR S hS hcard hball
    exact ⟨c, hcC, by linarith⟩
  · intro N C N' _ _
    obtain ⟨C', hc'⟩ := F.start (liveQuota N'.card k) (by exact le_max_left 1 _) N'
      (plan_live_capacity hk N'.card)
    refine ⟨C', hc', ?_⟩
    have hbound : Cost C C' ≤ C'.card := Finset.card_le_card Finset.sdiff_subset
    have hcard := (F.valid hc').1.1
    omega

#print axioms online_plan
#print axioms online_small

end MovingCenters
end

noncomputable section
namespace MovingCenters

open Finset

variable {X : Type*} [DecidableEq X] {D : Dist X} {M : Set X} {k : ℕ}

/-- The incoming plan has age t. The outgoing plan has enough time left to
finish the switch, even if it already ran for one period before the switch. -/
private def switching (P : ShortRule D M k) (N C : Finset X) : Prop :=
  Legal M k C ∧ ∃ (t a : ℕ) (A₀ A B U : Finset X) (p : X → X),
    t < period k ∧ a ≤ period k + t ∧ P.live a N A ∧ P.live t N B ∧
    (∀ x ∈ A₀, x ∈ M) ∧ U.card ≤ k - 9*t ∧ Parents D A₀ U p ∧
    Blend D A₀ A B U ∧ Required B U p ⊆ C

private theorem begin_switch (hk : 12 ≤ k) (P : ShortRule D M k)
    {a : ℕ} {N A : Finset X} (ha : P.live a N A) (hage : a ≤ period k) :
    switching P N A := by
  obtain ⟨B, hb⟩ := P.start N
  have la := (P.valid ha).1
  have lb := (P.valid hb).1
  have hA : A.Nonempty := card_pos.mp (by rw [la.1]; omega)
  have hex := fun b => exists_min_image A (D.d b) hA
  let p := fun b => Classical.choose (hex b)
  have hp : Parents D A B p := fun b _ => Classical.choose_spec (hex b)
  refine ⟨la, 0, a, A, A, B, B, p, (period_bounds hk).1, hage, ha, hb,
    la.2, by simp [lb.1], hp, ?_, ?_⟩
  · refine ⟨Subset.refl _, Or.inr ⟨id, ?_, ?_⟩⟩
    · simp
    · exact fun _ _ _ _ he => he
  · rw [Required, Finset.sdiff_self, Finset.empty_union]
    exact image_subset_iff.mpr fun b hb => (hp b hb).1

private theorem advance_switch (hk : 12 ≤ k) (P : ShortRule D M k)
    {N C N' : Finset X} (hs : switching P N C) (hn : Change N N') :
    ∃ C', switching P N' C' ∧ Cost C C' ≤ 15 := by
  obtain ⟨lc, t, a, A₀, A, B, U, p, ht, hage, ha, hb, h₀, hu, hp, blend, keep⟩ := hs
  obtain ⟨A', ha', da⟩ := P.move ha (by omega) hn
  obtain ⟨B', hb', db⟩ := P.move hb (by omega) hn
  obtain ⟨lb', cb⟩ := P.valid hb'
  have back : Cost B' B ≤ 2 := by
    have hs := (P.valid hb).1.1.trans lb'.1.symm
    have h₁ := card_sdiff_add_card_inter B B'
    have h₂ := card_sdiff_add_card_inter B' B
    rw [inter_comm B' B] at h₂
    unfold Cost at db ⊢
    omega
  -- The finite set is only needed to keep the filled committee feasible.
  let S := A₀ ∪ C ∪ B'
  have hS : ∀ x ∈ S, x ∈ M := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_union.mp hx).elim (h₀ x) (lc.2 x)
    · exact lb'.2 x hx
  have h₀S : A₀ ⊆ S := Subset.trans subset_union_left subset_union_left
  have hcS : C ⊆ S := Subset.trans subset_union_right subset_union_left
  obtain ⟨V, C', hv, blend', keep', hc', hc'S, step, shrink, _⟩ :=
    switch_step blend (Subset.refl U) hp h₀S keep lc.1 hcS subset_union_right
      lb'.1 da db back ((P.valid ha').2 S hS) (cb S hS)
  refine ⟨C', ?_, step⟩
  have hsize : V.card ≤ k - 9*(t+1) := by omega
  by_cases ht' : t+1 < period k
  · exact ⟨⟨hc', fun x hx => hS x (hc'S hx)⟩, t+1, a+1, A₀, A', B', V, p, ht',
      by omega, ha', hb', h₀, hsize, fun b h => hp b (hv h), blend', keep'⟩
  -- All incoming sites are now required, so the new committee is exactly B'.
  have hL := (period_bounds hk).2.2
  have empty : V = ∅ := card_eq_zero.mp (by omega)
  simp [empty, Required] at keep'
  have eq := eq_of_subset_of_card_le keep' (le_of_eq (hc'.trans lb'.1.symm))
  rw [← eq]
  exact begin_switch hk P hb' ht

theorem online_switch {X : Type*} [DecidableEq X] {D : Dist X} {M : Set X} {k : ℕ}
    (hk : 12 ≤ k) (P : ShortRule D M k) : Nonempty (WinningRule D M k) := by
  refine ⟨⟨switching P, ?_, ?_, advance_switch hk P⟩⟩
  · intro N
    obtain ⟨A, ha⟩ := P.start N
    exact ⟨A, begin_switch hk P ha (Nat.zero_le _)⟩
  · rintro N C ⟨lc, t, a, A₀, A, B, U, p, _, _, ha, hb, _, _, hp, blend, keep⟩
    refine ⟨lc, ?_⟩
    intro T hT
    rw [show (189 : ℝ) = 3 * 63 by norm_num]
    exact blend_cover ((P.valid ha).2 T hT) ((P.valid hb).2 T hT)
      (by norm_num) hp (Subset.refl U) blend keep

#print axioms online_switch
end MovingCenters
end
