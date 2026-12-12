import QuotaPlan

noncomputable section
namespace MovingCenters

open Finset

variable {X : Type*} [DecidableEq X] {M C B U V T B' : Finset X} {k : ℕ} {p : X → X}

theorem fill (hc : C.card = k) (hm : C ⊆ M) (ht : T ⊆ M) (hs : T.card ≤ k) :
    ∃ C' : Finset X, C'.card = k ∧ C' ⊆ M ∧ T ⊆ C' ∧ Cost C C' ≤ Cost C T := by
  have hsize : k ≤ (C ∪ T).card := hc ▸ card_le_card (subset_union_left (s₁ := C) (s₂ := T))
  obtain ⟨C', hTC', hC', heq⟩ :=
    exists_subsuperset_card_eq (subset_union_right : T ⊆ C ∪ T) hs hsize
  refine ⟨C', heq, Subset.trans hC' (union_subset hm ht), hTC', card_le_card ?_⟩
  intro x hx
  obtain ⟨hx', hxc⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_union.mp (hC' hx')).resolve_left hxc, hxc⟩

theorem required_card (hu : U ⊆ B) (p : X → X) : (Required B U p).card ≤ B.card := by
  calc
    (Required B U p).card ≤ (B \ U).card + (U.image p).card := card_union_le _ _
    _ ≤ (B \ U).card + U.card := Nat.add_le_add_left card_image_le _
    _ = B.card := card_sdiff_add_card_eq_card hu

theorem required_cost (hu : V ⊆ U) (hr : Required B U p ⊆ C) :
    Cost C (Required B' V p) ≤ Cost B B' + ((U ∩ B') \ V).card := by
  refine le_trans (card_le_card ?_) (card_union_le (B' \ B) ((U ∩ B') \ V))
  intro x hx
  obtain ⟨hreq, hxc⟩ := mem_sdiff.mp hx
  rcases mem_union.mp hreq with hactive | hparent
  · obtain ⟨hx', hxv⟩ := mem_sdiff.mp hactive
    by_cases hxb : x ∈ B
    · have hxu : x ∈ U := by
        by_contra h
        exact hxc (hr (mem_union_left _ (mem_sdiff.mpr ⟨hxb, h⟩)))
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxu, hx'⟩, hxv⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx', hxb⟩)
  · exact (hxc (hr (mem_union_right _ (image_subset_image hu hparent)))).elim

#print axioms fill
#print axioms required_card
#print axioms required_cost

end MovingCenters
end

noncomputable section
namespace MovingCenters

variable {X : Type*} [DecidableEq X] {D : Dist X}

private def Matches (D : Dist X) (S B U : Finset X) (f : X → X) :=
  (∀ a ∈ S, f a ∈ B \ U ∧ ∀ b ∈ U, D.d a (f a) ≤ D.d a b) ∧
  Set.InjOn f ↑S

private theorem reserveOne {S B U : Finset X} {f : X → X} {a b : X}
    (h : Matches D S B U f) (ha : a ∉ S) (hb : b ∈ U) (hu : U ⊆ B)
    (hmin : ∀ c ∈ U, D.d a b ≤ D.d a c) :
    Matches D (insert a S) B (U.erase b) (fun x => if x = a then b else f x) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp only
      exact ⟨Finset.mem_sdiff.mpr ⟨hu hb, Finset.notMem_erase _ _⟩,
        fun c hc => hmin c (Finset.mem_of_mem_erase hc)⟩
    · have hne : x ≠ a := fun he => ha (he ▸ hx)
      simp only [ite_eq_right hne]
      obtain ⟨hxB, hxU⟩ := Finset.mem_sdiff.mp (h.1 x hx).1
      exact ⟨Finset.mem_sdiff.mpr ⟨hxB, fun hc => hxU (Finset.mem_of_mem_erase hc)⟩,
        fun c hc => (h.1 x hx).2 c (Finset.mem_of_mem_erase hc)⟩
  · intro x hx y hy he
    change (if x = a then b else f x) = (if y = a then b else f y) at he
    by_cases hxa : x = a
    · rw [ite_eq_left hxa] at he
      by_cases hya : y = a
      · exact hxa.trans hya.symm
      rw [ite_eq_right hya] at he
      have hys := Finset.mem_of_mem_insert_of_ne hy hya
      exact ((Finset.mem_sdiff.mp (h.1 y hys).1).2 (he ▸ hb)).elim
    rw [ite_eq_right hxa] at he
    have hxs := Finset.mem_of_mem_insert_of_ne hx hxa
    by_cases hya : y = a
    · rw [ite_eq_left hya] at he
      exact ((Finset.mem_sdiff.mp (h.1 x hxs).1).2 (he.symm ▸ hb)).elim
    rw [ite_eq_right hya] at he
    exact h.2 hxs (Finset.mem_of_mem_insert_of_ne hy hya) he

private theorem completeReservations {S B U : Finset X} {f : X → X}
    (hu : U ⊆ B) (h : Matches D S B U f) (M : Finset X)
    (hm : ∀ a ∈ M, a ∉ S) :
    ∃ V, V ⊆ U ∧ (V = ∅ ∨ ∃ g, Matches D (M ∪ S) B V g) ∧
      (U \ V).card ≤ M.card := by
  induction M using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    exact ⟨U, Finset.Subset.refl _, Or.inr ⟨f, h⟩, by simp⟩
  | @insert a M ha ih =>
    obtain ⟨W, hw, hmatch, hcard⟩ := ih (fun x hx => hm x (Finset.mem_insert_of_mem hx))
    rw [Finset.card_insert_of_notMem ha, Finset.insert_union]
    by_cases hw0 : W = ∅
    · exact ⟨W, hw, Or.inl hw0, Nat.le.step hcard⟩
    obtain ⟨g, hg⟩ := hmatch.resolve_left hw0
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image W (D.d a)
      (Finset.nonempty_iff_ne_empty.mpr hw0)
    have hnew : a ∉ M ∪ S := by
      intro hx
      exact (Finset.mem_union.mp hx).elim ha (hm a (Finset.mem_insert_self _ _))
    refine ⟨W.erase b, (Finset.erase_subset _ _).trans hw,
      Or.inr ⟨_, reserveOne hg hnew hb (hw.trans hu) hmin⟩, ?_⟩
    have hsub : U \ W.erase b ⊆ insert b (U \ W) := by
      intro x hx
      obtain ⟨hxu, hxw⟩ := Finset.mem_sdiff.mp hx
      by_cases he : x = b
      · exact Finset.mem_insert.mpr (.inl he)
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨hxu, fun hmem => hxw (Finset.mem_erase.mpr ⟨he, hmem⟩)⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard))

theorem repair {X : Type*} [DecidableEq X] {D : Dist X} {A₀ A B U A' B' : Finset X}
    (h : Blend D A₀ A B U) (ha : Cost A A' ≤ 2) (hb : Cost B' B ≤ 2) :
    ∃ V, V ⊆ U ∧ Blend D A₀ A' B' V ∧ ((U ∩ B') \ V).card ≤ 4 := by
  rcases h.2 with hu | ⟨f, hf⟩
  · subst U
    exact ⟨∅, Finset.empty_subset _, ⟨Finset.empty_subset _, Or.inl rfl⟩, by simp⟩
  let S := (A' \ A₀).filter (fun x => x ∈ A ∧ f x ∈ B')
  let M := (A' \ A₀) \ S
  have hs : S ⊆ A \ A₀ := by
    intro x hx
    obtain ⟨hx', hxA, _⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxA, (Finset.mem_sdiff.mp hx').2⟩
  have hkeep : Matches D S B' (U ∩ B') f := by
    refine ⟨?_, hf.2.mono (show (↑S : Set X) ⊆ ↑(A \ A₀) from fun _ hx => hs hx)⟩
    intro x hx
    obtain ⟨hxB, hmin⟩ := hf.1 x (hs hx)
    exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2.2,
      fun hmem => (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hmem).1⟩,
      fun b hmem => hmin b (Finset.mem_inter.mp hmem).1⟩
  have hold : M ∩ A ⊆ A \ A₀ := by
    intro x hx
    obtain ⟨hxm, hxA⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxA, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxm).1).2⟩
  have hlost : (M ∩ A).image f ⊆ B \ B' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxm, hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨hx', hxS⟩ := Finset.mem_sdiff.mp hxm
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hf.1 x (hold hx)).1).1,
      fun hmem => hxS (Finset.mem_filter.mpr ⟨hx', hxA, hmem⟩)⟩
  have hcount : (M ∩ A).card ≤ 2 := by
    have hinj : Set.InjOn f ↑(M ∩ A) := hf.2.mono (fun _ hx => hold hx)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hlost).trans hb
  have hcover : M ⊆ (A' \ A) ∪ (M ∩ A) := by
    intro x hx
    apply Finset.mem_union.mpr
    by_cases hxa : x ∈ A
    · exact .inr (Finset.mem_inter.mpr ⟨hx, hxa⟩)
    exact .inl (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1, hxa⟩)
  have hsize : M.card ≤ 4 := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hcount))
  obtain ⟨V, hv, hres, hcard⟩ := completeReservations Finset.inter_subset_right hkeep M
    (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  have heq : M ∪ S = A' \ A₀ := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  rw [heq] at hres
  exact ⟨V, hv.trans Finset.inter_subset_left, ⟨hv.trans Finset.inter_subset_right, hres⟩,
    hcard.trans hsize⟩

#print axioms repair
end MovingCenters
end

noncomputable section
namespace MovingCenters

open Finset

variable {X : Type*} [DecidableEq X] {D : Dist X}
  {M N C A₀ B₀ A B U A' B' : Finset X} {p : X → X} {k h : ℕ}

private theorem shrink_blend {V : Finset X} (bc : Blend D A₀ A B U) (hv : V ⊆ U) :
    Blend D A₀ A B V := by
  refine ⟨Subset.trans hv bc.1, ?_⟩
  rcases bc.2 with he | ⟨f, hf⟩
  · exact Or.inl (subset_empty.mp (he ▸ hv))
  right
  refine ⟨f, ?_, hf.2⟩
  intro a ha
  obtain ⟨hactive, hnear⟩ := hf.1 a ha
  obtain ⟨hb, hu⟩ := mem_sdiff.mp hactive
  exact ⟨mem_sdiff.mpr ⟨hb, fun h => hu (hv h)⟩, fun b h => hnear b (hv h)⟩

theorem switch_step (bc : Blend D A₀ A B U) (hu : U ⊆ B₀) (hp : Parents D A₀ B₀ p)
    (ha0 : A₀ ⊆ M) (hr : Required B U p ⊆ C) (hc : C.card = k) (hcm : C ⊆ M)
    (hbm : B' ⊆ M) (hbk : B'.card = k) (ha : Cost A A' ≤ 2) (hb : Cost B B' ≤ 2)
    (hback : Cost B' B ≤ 2) (ca : Covers D M N A' h 63) (cb : Covers D M N B' h 63) :
    ∃ V C', V ⊆ U ∧ Blend D A₀ A' B' V ∧ Required B' V p ⊆ C' ∧ C'.card = k ∧
      C' ⊆ M ∧ Cost C C' ≤ 15 ∧ V.card ≤ U.card - 9 ∧ Covers D M N C' h 189 := by
  obtain ⟨W, hwu, bw, hloss⟩ := repair bc ha hback
  obtain ⟨V, _, hvw, hvcard⟩ :=
    exists_subsuperset_card_eq (empty_subset W) (by simp) (Nat.sub_le W.card 9)
  have hvu := Subset.trans hvw hwu
  have hv0 := Subset.trans hvu hu
  have bv := shrink_blend bw hvw
  have hreq : Required B' V p ⊆ M := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hbm (mem_sdiff.mp hx).1
    · obtain ⟨b, hbv, rfl⟩ := mem_image.mp hx
      exact ha0 (hp b (hv0 hbv)).1
  obtain ⟨C', hc', hc'm, hkeep, hcost⟩ :=
    fill hc hcm hreq ((required_card bv.1 p).trans_eq hbk)
  refine ⟨V, C', hvu, bv, hkeep, hc', hc'm, ?_, ?_, ?_⟩
  · have hw : W ⊆ U ∩ B' := subset_inter hwu bw.1
    have hwsize := card_sdiff_add_card_eq_card hw
    have hvsize := card_sdiff_add_card_eq_card (Subset.trans hvw hw)
    have hdrop : ((U ∩ B') \ V).card ≤ 13 := by omega
    exact (hcost.trans (required_cost hvu hr)).trans (Nat.add_le_add hb hdrop)
  · exact hvcard.le.trans (Nat.sub_le_sub_right (card_le_card hwu) 9)
  · convert blend_cover ca cb (by norm_num) hp hv0 bv hkeep using 1
    norm_num

#print axioms switch_step

end MovingCenters
end

noncomputable section
namespace MovingCenters

open Finset

variable {X : Type*} [DecidableEq X] {D : Dist X}

omit [DecidableEq X] in
private theorem choose_parents {A B : Finset X} (ha : A.Nonempty) :
    ∃ p, Parents D A B p := by
  have hex := fun b => exists_min_image A (D.d b) ha
  exact ⟨fun b => Classical.choose (hex b), fun b _ => Classical.choose_spec (hex b)⟩

private theorem reverse_cost {B B' : Finset X} (hs : B.card = B'.card)
    (hc : Cost B B' ≤ 2) : Cost B' B ≤ 2 := by
  have h₁ := card_sdiff_add_card_inter B B'
  have h₂ := card_sdiff_add_card_inter B' B
  rw [inter_comm B' B] at h₂
  unfold Cost at hc ⊢
  omega

private theorem initial_blend (A B : Finset X) : Blend D A A B B := by
  refine ⟨fun _ h => h, Or.inr ⟨id, ?_, ?_⟩⟩
  · simp
  · exact fun _ _ _ _ he => he

theorem interpolation {M : Finset X} {k L : ℕ} (hk : 0 < k) (hL : k ≤ 9*L)
    (N A B : ℕ → Finset X) (h : ℕ → ℕ)
    (legal : ∀ t ≤ L, (A t).card = k ∧ (B t).card = k ∧ A t ⊆ M ∧ B t ⊆ M ∧
      0 < h t ∧ Covers D M (N t) (A t) (h t) 63 ∧ Covers D M (N t) (B t) (h t) 63)
    (cost : ∀ t < L, Cost (A t) (A (t+1)) ≤ 2 ∧ Cost (B t) (B (t+1)) ≤ 2) :
    ∃ C : ℕ → Finset X, C 0 = A 0 ∧ C L = B L ∧
      (∀ t ≤ L, (C t).card = k ∧ C t ⊆ M ∧ Fair D M (N t) (C t) (h t) 190) ∧
      ∀ t < L, Cost (C t) (C (t+1)) ≤ 15 := by
  obtain ⟨ha₀, hb₀, ham, _, hh₀, ca₀, cb₀⟩ := legal 0 (Nat.zero_le L)
  obtain ⟨p, hp⟩ := choose_parents (D := D) (A := A 0) (B := B 0)
    (card_pos.mp (ha₀.symm ▸ hk))
  have buildPath : ∀ n ≤ L, ∃ (C : ℕ → Finset X) (U : Finset X),
      C 0 = A 0 ∧
      (∀ t ≤ n, (C t).card = k ∧ C t ⊆ M ∧ Fair D M (N t) (C t) (h t) 190) ∧
      (∀ t < n, Cost (C t) (C (t+1)) ≤ 15) ∧
      U ⊆ B 0 ∧ U.card ≤ k - 9*n ∧ Blend D (A 0) (A n) (B n) U ∧
      Required (B n) U p ⊆ C n := by
    intro n
    induction n with
    | zero =>
      intro _
      have keep : Required (B 0) (B 0) p ⊆ A 0 := by
        rw [Required, Finset.sdiff_self, Finset.empty_union]
        exact image_subset_iff.mpr fun b hb => (hp b hb).1
      have bc := initial_blend (D := D) (A 0) (B 0)
      refine ⟨A, B 0, rfl, ?_, ?_, fun _ h => h, by simp [hb₀], bc, keep⟩
      · intro t ht
        have : t = 0 := by omega
        subst t
        refine ⟨ha₀, ham, ?_⟩
        rw [show (190 : ℝ) = 3 * 63 + 1 by norm_num]
        exact (blend_cover ca₀ cb₀ (by norm_num) hp (fun _ h => h) bc keep).fair hh₀
      · intro t ht
        omega
    | succ n ih =>
      intro hn
      obtain ⟨C, U, hstart, good, moves, hu, hsize, bc, keep⟩ := ih (by omega)
      obtain ⟨hc, hcm, _⟩ := good n le_rfl
      obtain ⟨_, hb, _, hbm, hh, ca, cb⟩ := legal (n+1) hn
      obtain ⟨da, db⟩ := cost n hn
      have back := reverse_cost (((legal n (by omega)).2.1).trans hb.symm) db
      obtain ⟨V, T, hv, bc', keep', ht, htm, step, shrink, cover⟩ :=
        switch_step bc hu hp ham keep hc hcm hbm hb da db back ca cb
      let F := fun t => if t = n+1 then T else C t
      have old : ∀ t ≤ n, F t = C t := by
        intro t htn
        simp [F, show t ≠ n+1 by omega]
      have new : F (n+1) = T := by simp [F]
      refine ⟨F, V, (old 0 (Nat.zero_le n)).trans hstart, ?_, ?_,
        fun _ h => hu (hv h), by omega, bc', ?_⟩
      · intro t htn
        by_cases e : t = n+1
        · rw [e, new, show (190 : ℝ) = 189 + 1 by norm_num]
          exact ⟨ht, htm, cover.fair hh⟩
        · rw [old t (by omega)]
          exact good t (by omega)
      · intro t htn
        rw [old t (by omega)]
        by_cases e : t = n
        · rw [e, new]
          exact step
        · rw [old (t+1) (by omega)]
          exact moves t (by omega)
      · rw [new]
        exact keep'
  obtain ⟨C, U, hstart, good, moves, _, hsize, _, keep⟩ := buildPath L le_rfl
  have hu : U = ∅ := card_eq_zero.mp (by omega)
  simp [hu, Required] at keep
  have hend := eq_of_subset_of_card_le keep
    (le_of_eq ((good L le_rfl).1.trans (legal L le_rfl).2.1.symm))
  exact ⟨C, hstart, hend.symm, good, moves⟩

#print axioms interpolation

end MovingCenters
end
