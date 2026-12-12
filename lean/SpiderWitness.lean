import SpiderProperties
import SpiderArms

/-!
# Realizing the two profiles in the spider threshold problem

See §§1 and 4 of wang-spider-threshold/PROOF.md. The underlying vertex types
retain each arm label, so repetitions of a length do not identify vertices.
-/

open SimpleGraph
open scoped Classical

namespace Spider.Witness

variable {n p : ℕ} {X : Group}

/-- Count initial vertex subsets, independently of how many force sequences work. -/
noncomputable def count {V : Type} (T : SimpleGraph V) : ℕ :=
  Nat.card {B : Set V // Good T B}

/-- The order, leaf count and value of the connected forcing polynomial at one. -/
structure Stats {V : Type} [Fintype V] (T : SimpleGraph V) (n p : ℕ) (score : ℚ) : Prop where
  tree : T.IsTree
  order : Nat.card V = n
  leaves : Nat.card {v : V // T.degree v = 1} = p
  sets : (count T : ℚ) = score

section Stem

variable {S : Type} {A : S → Type} [Fintype S] [∀ s, Fintype (A s)]
    {d : ∀ s, A s → ℕ} {K : SimpleGraph S} [K.LocallyFinite]

/-- All stem vertices are mandatory here. Remove the stem condition in
the counting theorem by an equivalence preserving the underlying subset. -/
theorem count_armGraph (ht : K.IsTree) (hd : ∀ s a, 0 < d s a)
    (h₃ : ∀ s, 3 ≤ K.degree s + Fintype.card (A s)) :
    (count (armGraph d K) : ℚ) = C (G d) := by
  let e : {B : Set (ArmVertex d) // Good (armGraph d K) B} ≃ StemGoodSets d K :=
    Equiv.subtypeEquivRight fun _ =>
      ⟨fun hg => ⟨hg.containsStem_of_degree_ge_three ht hd h₃, hg⟩, fun h => h.2⟩
  rw [count, Nat.card_congr e, Nat.card_eq_fintype_card]
  exact card_stemGoodSets d K ht.connected hd

/-- Convert a valid profile on a tree of branch vertices to graph statistics. -/
theorem stats_armGraph {D : Profile} (ht : K.IsTree) (hd : ∀ s a, 0 < d s a)
    (h₃ : ∀ s, 3 ≤ K.degree s + Fintype.card (A s))
    (he : G d = D) (hv : Valid n p D) : Stats (armGraph d K) n p (C D) := by
  subst D
  refine ⟨armGraph_isTree d ht, ?_, ?_, count_armGraph ht hd h₃⟩
  · rw [Nat.card_eq_fintype_card, ← order_G d, add_comm]
    exact hv.2.2
  · rw [Nat.card_eq_fintype_card, card_armGraph_leaves (H := K) hd
        (fun s => le_trans (by decide : 2 ≤ 3) (h₃ s)), ← card_join_G d]
    exact hv.2.1

/-- Branch vertices are precisely stem vertices when every stem degree
after attachment is at least three. -/
theorem branch_iff (v : ArmVertex d) (hd : ∀ s a, 0 < d s a)
    (h₃ : ∀ s, 3 ≤ K.degree s + Fintype.card (A s)) :
    3 ≤ (armGraph d K).degree v ↔ ∃ s, v = stemV d s := by
  rcases v with s | ⟨s, a, i⟩
  · exact iff_of_true ((h₃ s).trans_eq (degree_stemV K hd s).symm) ⟨s, rfl⟩
  · change 3 ≤ (armGraph d K).degree (armV d s a i) ↔ _
    rw [degree_armV]
    constructor
    · split <;> omega
    · rintro ⟨_, h⟩
      cases h

end Stem

private theorem small_complete_tree (S : Type) [Fintype S] [Nonempty S] [DecidableEq S]
    (hc : Fintype.card S = 1 ∨ Fintype.card S = 2) : (completeGraph S).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
    card_edgeFinset_top_eq_card_choose_two]
  rcases hc with h | h <;> rw [h] <;> decide

/-- Enumerate a multiset with its multiplicities. -/
theorem label_lengths (hc : X.card = p) : ∃ l : Fin p → ℕ, lengths l = X := by
  have h : X.toList.length = p := by simpa using hc
  rw [← h]
  exact ⟨X.toList.get, by rw [lengths, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

theorem mem_lengths (l : Fin p → ℕ) (i : Fin p) : l i ∈ lengths l :=
  Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Attach one labelled group to the unique point of the singleton tree. -/
abbrev single (l : Fin p → ℕ) : ∀ _ : Unit, Fin p → ℕ := fun _ => l

abbrev spiderGraph (l : Fin p → ℕ) := armGraph (single l) (completeGraph Unit)

theorem single_profile (l : Fin p → ℕ) : G (single l) = lengths l ::ₘ 0 := by
  rw [G, Finset.univ_unique]
  rfl

/-- Positive lengths suffice for the graph count, without a balance condition. -/
theorem spider_stats (hp : 5 ≤ p) (hv : Valid n p (X ::ₘ 0))
    {l : Fin p → ℕ} (hl : lengths l = X) :
    Stats (spiderGraph l) n p (F X) := by
  have hpos : Pos X := by simpa using hv.1
  have hd : ∀ s i, 0 < single l s i :=
    fun _ i => hpos _ (hl ▸ mem_lengths l i)
  have hc : C (X ::ₘ 0) = F X := by simp [C]
  rw [← hc]
  apply stats_armGraph (small_complete_tree Unit (.inl Fintype.card_unit)) hd _ _ hv
  · intro s
    simp only [complete_graph_degree, Fintype.card_unit, Fintype.card_fin]
    omega
  · rw [single_profile, hl]

/-- Arm labels at the two adjacent stem vertices. -/
def splitSize (p : ℕ) : Bool → ℕ
  | true => p / 2
  | false => p - p / 2

abbrev twinLengths (p : ℕ) : ∀ s : Bool, Fin (splitSize p s) → ℕ :=
  fun _ _ => H p

abbrev twinGraph (p : ℕ) := armGraph (twinLengths p) (completeGraph Bool)

theorem twin_profile (p : ℕ) : G (twinLengths p) = twins p := by
  have hl (s : Bool) : lengths (twinLengths p s) =
      Multiset.replicate (splitSize p s) (H p) := by
    unfold lengths twinLengths
    rw [Multiset.map_const']
    change Multiset.replicate (Fintype.card (Fin (splitSize p s))) _ = _
    rw [Fintype.card_fin]
  rw [G, Fintype.univ_bool, Finset.insert_val_of_notMem (by decide : true ∉ ({false} : Finset Bool)),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, hl, hl]
  rfl

theorem twin_degrees (hp : 5 ≤ p) (s : Bool) :
    3 ≤ (completeGraph Bool).degree s + Fintype.card (Fin (splitSize p s)) ∧
    (completeGraph Bool).degree s + Fintype.card (Fin (splitSize p s)) < p := by
  rw [complete_graph_degree, Fintype.card_bool, Fintype.card_fin]
  cases s <;> simp only [splitSize] <;> omega

theorem twin_stats (hp : 5 ≤ p) :
    Stats (twinGraph p) (p * H p + 2) p (C (twins p)) :=
  stats_armGraph (small_complete_tree Bool (.inr Fintype.card_bool))
    (d := twinLengths p) (fun _ _ => h_pos hp) (fun s => (twin_degrees hp s).1)
    (twin_profile p) (twins_ok hp).1

/-- A realization includes the labelled construction up to isomorphism and
identifies the unique branch vertex inside the witness graph itself. -/
structure OneHub {V : Type} [Fintype V] (T : SimpleGraph V) (n p : ℕ) (X : Group)
    : Prop extends Stats T n p (F X) where
  arms : ∃ l : Fin p → ℕ, lengths l = X ∧ (∀ i, 0 < l i) ∧
    (∀ i j, l j ≤ l i + 1) ∧ Nonempty (spiderGraph l ≃g T)
  hub : ∃ u, T.degree u = p ∧ ∀ v, 3 ≤ T.degree v ↔ v = u

/-- The isomorphism fixes the entire two-group construction up to relabelling.
The displayed degrees include the edge connecting the two branch vertices. -/
structure TwoHubs {V : Type} [Fintype V] (T : SimpleGraph V) (p : ℕ)
    : Prop extends Stats T (p * H p + 2) p (C (twins p)) where
  arms : Nonempty (twinGraph p ≃g T)
  hubs : ∃ u v, T.Adj u v ∧ T.degree u = 1 + p / 2 ∧ T.degree v = 1 + (p - p / 2) ∧
    ∀ w, 3 ≤ T.degree w ↔ w = u ∨ w = v

theorem oneHub_exists (hp : 5 ≤ p) (hv : Valid n p (X ::ₘ 0)) (hb : Bal X) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), OneHub T n p X := by
  have hpos : Pos X := by simpa using hv.1
  obtain ⟨l, hl⟩ := label_lengths (X := X) (p := p) (by simpa using hv.2.1)
  have hm (i : Fin p) : l i ∈ X := hl ▸ mem_lengths l i
  have hd : ∀ s i, 0 < single l s i := fun _ i => hpos _ (hm i)
  have hdeg (s : Unit) :
      (completeGraph Unit).degree s + Fintype.card (Fin p) = p := by simp
  refine ⟨_, inferInstance, spiderGraph l, spider_stats hp hv hl,
    ⟨l, hl, fun i => hpos _ (hm i), fun i j => hb _ (hm i) _ (hm j), ⟨Iso.refl⟩⟩,
    stemV (single l) (), ?_, ?_⟩
  · exact (degree_stemV (completeGraph Unit) hd ()).trans (hdeg ())
  · intro v
    exact (branch_iff (K := completeGraph Unit) v hd
      (fun s => by rw [hdeg]; omega)).trans
      ⟨by rintro ⟨⟨⟩, rfl⟩; rfl, fun h => ⟨(), h⟩⟩

/-- Direct input in terms of the multiset of lengths. No lower bound on
the order beyond the one implied by positivity is needed. -/
theorem oneHub_exists_of_group (hp : 5 ≤ p) (hpos : Pos X) (hb : Bal X)
    (hc : X.card = p) (hn : X.sum + 1 = n) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), OneHub T n p X := by
  apply oneHub_exists hp _ hb
  simpa only [Valid, Multiset.join_cons, Multiset.join_zero, add_zero,
    Multiset.card_cons, Multiset.card_zero] using And.intro hpos (And.intro hc hn)

theorem twoHubs_exists (hp : 5 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V), TwoHubs T p := by
  have hd : ∀ s i, 0 < twinLengths p s i := fun _ _ => h_pos hp
  have hdeg (s : Bool) :
      (twinGraph p).degree (stemV (twinLengths p) s) = 1 + splitSize p s := by
    unfold twinGraph
    rw [degree_stemV (completeGraph Bool) hd, complete_graph_degree, Fintype.card_bool,
      Fintype.card_fin]
  refine ⟨_, inferInstance, twinGraph p, twin_stats hp, ⟨Iso.refl⟩,
    stemV (twinLengths p) true, stemV (twinLengths p) false,
    ArmAdj.stem (by decide : (completeGraph Bool).Adj true false),
    hdeg true, hdeg false, ?_⟩
  intro w
  apply (branch_iff (K := completeGraph Bool) w hd (fun s => (twin_degrees hp s).1)).trans
  constructor
  · rintro ⟨s, rfl⟩
    cases s
    · exact .inr rfl
    · exact .inl rfl
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

variable {V W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {U : SimpleGraph W}

theorem TwoHubs.degree_lt (h : TwoHubs U p) (hp : 5 ≤ p) (w : W) : U.degree w < p := by
  obtain ⟨u, v, _, hu, hv, hall⟩ := h.hubs
  by_cases h₃ : 3 ≤ U.degree w
  · rcases (hall w).mp h₃ with rfl | rfl <;> omega
  · omega

/-- No order equality or score comparison is needed to separate the shapes. -/
theorem nonisomorphic (hp : 5 ≤ p) (ht : OneHub T n p X) (hu : TwoHubs U p) :
    ¬ Nonempty (T ≃g U) := by
  obtain ⟨v, hv, _⟩ := ht.hub
  rintro ⟨e⟩
  exact (hu.degree_lt hp (e v)).ne ((e.degree_eq v).trans hv)

/-- At the last tie these are genuinely different trees with the same
number of connected zero forcing sets, as an equality of natural numbers. -/
theorem tie_exists (hp : 5 ≤ p) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (T : SimpleGraph V) (U : SimpleGraph W),
      OneHub T (p * H p + 2) p (tieSpider p) ∧ TwoHubs U p ∧
      count T = count U ∧ ¬ Nonempty (T ≃g U) := by
  obtain ⟨V, iV, T, ht⟩ := oneHub_exists hp (tie_spider_ok hp).1 (tie_spider_ok hp).2
  obtain ⟨W, iW, U, hu⟩ := twoHubs_exists hp
  refine ⟨V, W, iV, iW, T, U, ht, hu, ?_, nonisomorphic hp ht hu⟩
  exact Nat.cast_injective (R := ℚ)
    (ht.sets.trans (hu.sets.trans (tie_count hp (twins_ok hp).2.1)).symm)

/-- The same pair can be requested with any valid balanced input profile
at the tie order, by uniqueness of the balanced multiset. -/
theorem tie_exists_for (hp : 5 ≤ p) (hv : Valid (p * H p + 2) p (X ::ₘ 0)) (hb : Bal X) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (T : SimpleGraph V) (U : SimpleGraph W),
      OneHub T (p * H p + 2) p X ∧ TwoHubs U p ∧
      Nat.card {B : Set V // Good T B} = Nat.card {B : Set W // Good U B} ∧
      ¬ Nonempty (T ≃g U) := by
  rw [same_spider hv (tie_spider_ok hp).1 hb (tie_spider_ok hp).2]
  exact tie_exists hp


#print axioms count_armGraph
#print axioms stats_armGraph
#print axioms branch_iff
#print axioms small_complete_tree
#print axioms label_lengths
#print axioms mem_lengths
#print axioms single_profile
#print axioms spider_stats
#print axioms twin_profile
#print axioms twin_degrees
#print axioms twin_stats
#print axioms oneHub_exists
#print axioms oneHub_exists_of_group
#print axioms twoHubs_exists
#print axioms TwoHubs.degree_lt
#print axioms nonisomorphic
#print axioms tie_exists
#print axioms tie_exists_for

end Spider.Witness
