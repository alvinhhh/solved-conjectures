import AffineDefs
import Mathlib.SetTheory.Cardinal.Arithmetic

open Cardinal Set
universe u

namespace AffineTiles

variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]

/-- A covered target can reuse one seed of each color. -/
private theorem chooseStep (h : CanExtend K E) (A B : Set E) (x : E) :
    ∃ p : E × E, A.Nonempty → B.Nonempty → Packing K A B → #(A ∪ B : Set E) < #E →
      Packing K (insert p.1 A) (insert p.2 B) ∧ Covers K (insert p.1 A) (insert p.2 B) x := by
  by_cases ok : A.Nonempty ∧ B.Nonempty ∧ Packing K A B ∧ #(A ∪ B : Set E) < #E
  · obtain ⟨ha, hb, hp, hs⟩ := ok
    by_cases hx : Covers K A B x
    · obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      refine ⟨(a, b), fun _ _ _ _ => ?_⟩
      simpa only [insert_eq_of_mem ha, insert_eq_of_mem hb] using And.intro hp hx
    · obtain ⟨a, b, _, _, hp', hx'⟩ := h A B ha hb hp hs x hx
      exact ⟨(a, b), fun _ _ _ _ => ⟨hp', hx'⟩⟩
  · exact ⟨(x, x), fun ha hb hp hs => (ok ⟨ha, hb, hp, hs⟩).elim⟩

section Order

variable [LinearOrder E]

omit [AddCommGroup E] in
/-- Record just the pair chosen at each index, using only strictly earlier pairs. -/
private theorem buildPairs [WellFoundedLT E] (U V : Set E)
    (pick : Set E → Set E → E → E × E) :
    ∃ f : E → E × E, ∀ i : E,
      f i = pick (U ∪ (fun j => (f j).1) '' Iio i) (V ∪ (fun j => (f j).2) '' Iio i) i := by
  let step (i : E) (prev : (j : E) → j < i → E × E) :=
    pick (U ∪ range (fun j : Iio i => (prev j.1 j.2).1))
         (V ∪ range (fun j : Iio i => (prev j.1 j.2).2)) i
  refine ⟨wellFounded_lt.fix (C := fun _ : E => E × E) step, fun i => ?_⟩
  rw [image_eq_range, image_eq_range]
  exact wellFounded_lt.fix_eq (C := fun _ : E => E × E) step i

omit [AddCommGroup E] in
private theorem appearsBy {D A : Set E} {f : E → E} (hd : D.Nonempty) {a : E}
    (ha : a ∈ A ∪ f '' D) : ∃ i ∈ D, ∀ j ≥ i, a ∈ A ∪ f '' Iic j := by
  rcases ha with ha | ⟨i, hi, rfl⟩
  · exact ⟨hd.choose, hd.choose_spec, fun _ _ => Or.inl ha⟩
  · exact ⟨i, hi, fun _ hij => Or.inr ⟨i, hij, rfl⟩⟩

/-- Each disjointness or uniqueness test uses at most four points, so they can
all be tested at a single earlier stage, even at a limit. -/
private theorem packingUnion {U V D : Set E} {f g : E → E} (hp : Packing K U V)
    (hs : ∀ i ∈ D, Packing K (U ∪ f '' Iic i) (V ∪ g '' Iic i)) :
    Packing K (U ∪ f '' D) (V ∪ g '' D) := by
  rcases D.eq_empty_or_nonempty with rfl | hd
  · simpa using hp
  have hm {i j : E} (hi : i ∈ D) (hj : j ∈ D) : max i j ∈ D :=
    max_rec (fun _ => hi) (fun _ => hj)
  constructor
  · apply Set.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, hi, hia⟩ := appearsBy hd ha
    obtain ⟨j, hj, hjb⟩ := appearsBy hd hb
    exact Set.disjoint_left.mp (hs _ (hm hi hj)).1 (hia _ (le_max_left i j))
      (hjb _ (le_max_right i j))
  · intro a ha b hb c hc d hd' s t he
    obtain ⟨i, hi, hia⟩ := appearsBy hd ha
    obtain ⟨j, hj, hjb⟩ := appearsBy hd hb
    obtain ⟨k, hk, hkc⟩ := appearsBy hd hc
    obtain ⟨l, hl, hld⟩ := appearsBy hd hd'
    exact (hs _ (hm (hm hi hj) (hm hk hl))).2
      a (hia _ (le_max_of_le_left (le_max_left i j)))
      b (hjb _ (le_max_of_le_left (le_max_right i j)))
      c (hkc _ (le_max_of_le_right (le_max_left k l)))
      d (hld _ (le_max_of_le_right (le_max_right k l))) s t he

end Order

variable (K) [Infinite E]

/-- Extend finite nonempty seeds to a packing covering the entire space. -/
theorem completePacking (h : CanExtend K E) (U V : Set E) (hU : U.Nonempty)
    (hV : V.Nonempty) (hp : Packing K U V) (hf : (U ∪ V).Finite) :
    ∃ S T : Set E, U ⊆ S ∧ V ⊆ T ∧ Packing K S T ∧ ∀ x : E, Covers K S T x := by
  obtain ⟨ordE, wfE, horder⟩ := exists_ord_eq_type_lt E
  let pick := fun A B x => Classical.choose (chooseStep h A B x)
  obtain ⟨p, hrec⟩ := buildPairs U V pick
  let f := fun i => (p i).1
  let g := fun i => (p i).2
  have hstage : ∀ i : E, Packing K (U ∪ f '' Iic i) (V ∪ g '' Iic i) ∧
      Covers K (U ∪ f '' Iic i) (V ∪ g '' Iic i) i := by
    intro i
    apply (wellFounded_lt (α := E)).induction i
    intro i ih
    have hprev : Packing K (U ∪ f '' Iio i) (V ∪ g '' Iio i) :=
      packingUnion hp (fun j hj => (ih j (Set.mem_Iio.mp hj)).1)
    have hsmall (A : Set E) (ha : A.Finite) (q : E → E) : #(A ∪ q '' Iio i : Set E) < #E :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk E)
        ((mk_lt_aleph0_iff.mpr ha.to_subtype).trans_le (aleph0_le_mk E))
        (mk_image_le.trans_lt (mk_Iio_lt i horder)))
    have hsize := (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk E)
      (hsmall U (hf.subset subset_union_left) f) (hsmall V (hf.subset subset_union_right) g))
    let A := U ∪ f '' Iio i
    let B := V ∪ g '' Iio i
    have hstep := Classical.choose_spec (chooseStep h A B i)
      (hU.mono subset_union_left) (hV.mono subset_union_left) hprev hsize
    change Packing K (insert (pick A B i).1 A) (insert (pick A B i).2 B) ∧
      Covers K (insert (pick A B i).1 A) (insert (pick A B i).2 B) i at hstep
    rw [← hrec i] at hstep
    rw [← Iio_insert, image_insert_eq, image_insert_eq, union_insert, union_insert]
    exact hstep
  refine ⟨U ∪ f '' univ, V ∪ g '' univ, subset_union_left, subset_union_left,
    packingUnion hp (fun i _ => (hstage i).1), fun x => ?_⟩
  obtain ⟨a, ha, b, hb, t, he⟩ := (hstage x).2
  exact ⟨a, union_subset_union (Subset.refl U) (image_mono (subset_univ _)) ha,
    b, union_subset_union (Subset.refl V) (image_mono (subset_univ _)) hb, t, he⟩

end AffineTiles
