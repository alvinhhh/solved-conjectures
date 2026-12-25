import BurnFibre
import BurnSection

/-! Generating rank and maximal subsystems pass between a system and its triples. -/
namespace TripleBurn

/-- A homomorphism sends a generating set to a generating set of the image. -/
theorem image_generates {X Y : Type} {s : Op X} {t : Op Y} (p : X → Y)
    (hp : ∀ x y, p (s x y) = t (p x) (p y)) {U A : Set X} (ha : Generates s U A) :
    Generates t (p '' U) (p '' A) := by
  refine ⟨Set.image_mono ha.1, fun C hC hA => ?_⟩
  have h : U ⊆ p ⁻¹' C := by
    refine ha.2 _ (fun x hx y hy => ?_) (fun x hx => hA ⟨x, hx, rfl⟩)
    show p (s x y) ∈ C
    rw [hp]
    exact hC _ hx _ hy
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

variable {X : Type} [DecidableEq X] {s : Op X} {n : ℕ}

private theorem proj_closed {c : F} {K : Set (X × F)} (hk : Closed (triple s c) K) :
    Closed s (Prod.fst '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨_, hk x hx y hy, rfl⟩

private theorem above_closed {c : F} {U : Set X} (hu : Closed s U) :
    Closed (triple s c) (above U) := fun x hx y hy => hu x.1 hx y.1 hy

omit [DecidableEq X] in
private theorem fst_above (U : Set X) : Prod.fst '' above U = U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨(x, 0), hx, rfl⟩

omit [DecidableEq X] in
private theorem above_ne {U : Set X} (hu : U ≠ Set.univ) : above U ≠ Set.univ := by
  intro h
  apply hu
  rw [← fst_above U, h]
  exact Set.eq_univ_of_forall fun x => ⟨(x, 0), Set.mem_univ _, rfl⟩

/-- A closed set holding the zero lifts of a generating set projects onto the subsystem. -/
private theorem lift_covers {c : F} {U : Set X} {A : Finset X} (ha : Generates s U A)
    {K : Set (X × F)} (hk : Closed (triple s c) K) (h : ∀ a ∈ A, (a, (0 : F)) ∈ K) :
    U ⊆ Prod.fst '' K :=
  ha.2 _ (proj_closed hk) fun a hx => ⟨(a, 0), h a (Finset.mem_coe.1 hx), rfl⟩

theorem product_le (hs : Steiner s) (hx : Nonempty X) (hr : Rank s Set.univ n) :
    ∃ A : Finset (X × F), A.card ≤ n + 1 ∧ Generates (triple s 0) Set.univ A := by
  obtain ⟨⟨A, hcard, hA⟩, -⟩ := hr
  obtain ⟨a, ha⟩ : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h | h
    · obtain ⟨x⟩ := hx
      subst h
      exact absurd (hA.2 ∅ (fun _ h => h.elim) (by simp) (Set.mem_univ x)) (Set.notMem_empty x)
    · exact h
  refine ⟨insert (a, 1) (A.image fun x => (x, (0 : F))), ?_, Set.subset_univ _, ?_⟩
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans hcard) 1)
  · intro K hK hsub
    have h0 : ∀ x ∈ A, (x, (0 : F)) ∈ K := fun x hx =>
      hsub (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
    have h1 : (a, (1 : F)) ∈ K := hsub (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    exact fun x _ => fill_fibres hs (fun _ _ _ _ => Set.mem_univ _) hK (lift_covers hA hK h0)
      (Set.mem_univ a) (h0 a ha) h1 (by decide) (Set.mem_univ x.1)

private theorem bose_full [Fintype X] (hs : Steiner s) {U : Set X} (hu : Closed s U)
    (hU : 3 < U.ncard) {K : Set (X × F)} (hk : Closed (triple s 1) K)
    (he : U ⊆ Prod.fst '' K) : above U ⊆ K := by
  rcases section_or_full hs hu hk he with ⟨f, hf⟩ | h
  · exact absurd hf (no_section hs hu hU f)
  · exact h

theorem bose_rank [Fintype X] (hs : Steiner s) {U : Set X} (hu : Closed s U)
    (hU : 3 < U.ncard) (hr : Rank s U n) : Rank (triple s 1) (above U) n := by
  obtain ⟨⟨A, hcard, hA⟩, hmin⟩ := hr
  constructor
  · refine ⟨A.image fun x => (x, (0 : F)), Finset.card_image_le.trans hcard, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hA.1 (Finset.mem_coe.2 ha)
    · intro K hK hsub
      exact bose_full hs hu hU hK (lift_covers hA hK fun x hx =>
        hsub (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  · intro B hB
    have h := image_generates (t := s) Prod.fst (fun _ _ => rfl) hB
    rw [fst_above, ← Finset.coe_image] at h
    exact (hmin _ h).trans Finset.card_image_le

theorem bose_max [Fintype X] (hs : Steiner s) (hn : 3 < Fintype.card X) {K : Set (X × F)}
    (hk : MaxProper (triple s 1) K) : ∃ U : Set X, MaxProper s U ∧ K = above U := by
  obtain ⟨hc, hne, hmax⟩ := hk
  have hsub : K ⊆ above (Prod.fst '' K) := fun x hx => ⟨x, hx, rfl⟩
  have hU : Prod.fst '' K ≠ Set.univ := by
    intro h
    have hcard : 3 < (Set.univ : Set X).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      exact hn
    have hfull := bose_full hs (fun _ _ _ _ => Set.mem_univ _) hcard hc h.ge
    exact hne (Set.eq_univ_of_forall fun x => hfull (Set.mem_univ x.1))
  refine ⟨Prod.fst '' K, ⟨proj_closed hc, hU, fun C hC hKC hCne => ?_⟩,
    (hmax _ (above_closed (proj_closed hc)) hsub (above_ne hU)).symm⟩
  have h := hmax (above C) (above_closed hC) (fun x hx => hKC ⟨x, hx, rfl⟩) (above_ne hCne)
  rw [← h, fst_above]

end TripleBurn

#print axioms TripleBurn.image_generates
#print axioms TripleBurn.product_le
#print axioms TripleBurn.bose_rank
#print axioms TripleBurn.bose_max
