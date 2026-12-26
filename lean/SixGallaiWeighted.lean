import SixGallaiPartition

/-! The local colour count for triangle-free Gallai colourings.
The incident palette is the image of the actual edges at a vertex. -/
namespace SixGallai
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {col : V → V → C} {U I : Finset V} {X : V → Finset V} {K R : Finset C}

/-- Three neighbours in one colour would make a triangle in the other colour. -/
theorem NoMono.neighbours (nt : NoMono col U) {r s : C}
    (pal : Palette col U {r,s}) {v : V} (hv : v ∈ U) :
    ((U.erase v).filter (fun x => col v x = r)).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd⟩ := two_lt_card.mp (Nat.lt_of_not_ge h)
  simp only [mem_filter, mem_erase] at ha hb hd
  have edge : ∀ x ∈ U, ∀ y ∈ U, x ≠ v → y ≠ v → x ≠ y →
      col v x = r → col v y = r → col x y = s := by
    intro x hx y hy xv yv xy vx vy
    have hc := pal x hx y hy xy
    simp only [mem_insert, mem_singleton] at hc
    exact hc.resolve_left fun e =>
      nt r ⟨v, hv, x, hx, y, hy, xv.symm, yv.symm, xy, vx, vy, e⟩
  exact nt s ⟨a, ha.1.2, b, hb.1.2, d, hd.1.2, ab, ad, bd,
    edge a ha.1.2 b hb.1.2 ha.1.1 hb.1.1 ab ha.2 hb.2,
    edge a ha.1.2 d hd.1.2 ha.1.1 hd.1.1 ad ha.2 hd.2,
    edge b hb.1.2 d hd.1.2 hb.1.1 hd.1.1 bd hb.2 hd.2⟩

theorem NoMono.two_colours (nt : NoMono col U) (pal : Palette col U K)
    (two : K.card = 2) : U.card ≤ 5 := by
  obtain ⟨r, s, _, rfl⟩ := card_eq_two.mp two
  by_contra h
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by omega)
  have hr := nt.neighbours pal hv
  have pal' : Palette col U {s,r} := by rwa [pair_comm]
  have hs := nt.neighbours pal' hv
  let A := (U.erase v).filter (fun x => col v x = r)
  let D := (U.erase v).filter (fun x => col v x = s)
  have sub : U.erase v ⊆ A ∪ D := by
    intro x hx
    have c := pal v hv x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
    simp only [mem_insert, mem_singleton] at c
    exact mem_union.mpr (c.imp (fun e => mem_filter.mpr ⟨hx, e⟩)
      (fun e => mem_filter.mpr ⟨hx, e⟩))
  have size := (card_le_card sub).trans ((card_union_le A D).trans (Nat.add_le_add hr hs))
  rw [card_erase_of_mem hv] at size
  omega

omit [DecidableEq C] in
theorem Partition.external (p : Partition col U I X R) (v : Sees col I R)
    {i : V} (hi : i ∈ I) {c : C} (hc : c ∈ R) :
    ∃ z ∈ U, z ∉ X i ∧ ∀ x ∈ X i, col x z = c := by
  obtain ⟨j, hj, hij, e⟩ := v i hi c hc
  have rep := p.2.2.2.2.1 j hj
  exact ⟨j, p.reps hj, fun h => p.apart hi hj hij h rep rfl,
    fun x hx => ((p.2.2.2.2.2 i hi j hj hij).2 x hx j rep).trans e⟩

/-- Any internal edge in a base colour would complete a monochromatic triangle. -/
theorem Partition.remove_base (p : Partition col U I X R) (v : Sees col I R)
    (pal : Palette col U K) (nt : NoMono col U) {i : V} (hi : i ∈ I) :
    Palette col (X i) (K \ R) := by
  intro x hx y hy xy
  have sub := p.block_subset hi
  refine mem_sdiff.mpr ⟨pal x (sub hx) y (sub hy) xy, ?_⟩
  intro hc
  obtain ⟨z, hz, ho, e⟩ := p.external v hi hc
  exact nt (col x y) ⟨x, sub hx, y, sub hy, z, hz, xy,
    fun h => ho (h ▸ hx), fun h => ho (h ▸ hy), rfl, e x hx, e y hy⟩

/-- The full palette at a vertex is its internal palette plus all the base colours. -/
theorem Partition.incident_union (p : Partition col U I X R) (v : Sees col I R)
    {i x : V} (hi : i ∈ I) (hx : x ∈ X i) :
    incident col U x = incident col (X i) x ∪ R := by
  ext c
  constructor
  · intro hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    obtain ⟨yx, hyu⟩ := mem_erase.mp hy
    rw [← p.2.2.1] at hyu
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hyu
    by_cases ij : i = j
    · subst j
      exact mem_union_left _ (mem_image.mpr ⟨y, mem_erase.mpr ⟨yx, hyj⟩, rfl⟩)
    · have edge := p.2.2.2.2.2 i hi j hj ij
      rw [edge.2 x hx y hyj]
      exact mem_union_right _ edge.1
  · intro hc
    rcases mem_union.mp hc with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨yx, hyi⟩ := mem_erase.mp hy
      exact mem_image.mpr ⟨y, mem_erase.mpr ⟨yx, p.block_subset hi hyi⟩, rfl⟩
    · obtain ⟨z, hz, ho, e⟩ := p.external v hi h
      exact mem_image.mpr ⟨z, mem_erase.mpr ⟨fun h => ho (h.symm ▸ hx), hz⟩, e x hx⟩

theorem Partition.deficit (p : Partition col U I X R) (v : Sees col I R)
    (pal : Palette col U K) (nt : NoMono col U) {i x : V} (hi : i ∈ I) (hx : x ∈ X i) :
    ∀ n : ℕ, n - (incident col U x).card =
      n - R.card - (incident col (X i) x).card := by
  intro n
  have localPal := p.remove_base v pal nt hi
  have dis : Disjoint (incident col (X i) x) R :=
    disjoint_left.mpr fun _ hc => (mem_sdiff.mp (localPal.incident_subset hx hc)).2
  rw [p.incident_union v hi hx, card_union_of_disjoint dis]
  omega

/-- The exact decomposition works with any natural-valued weight on the deficit. -/
theorem Partition.weight_decomposition (p : Partition col U I X R)
    (v : Sees col I R) (pal : Palette col U K) (nt : NoMono col U) (n : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ U, f (n - (incident col U x).card) =
      ∑ i ∈ I, ∑ x ∈ X i, f (n - R.card - (incident col (X i) x).card) := by
  calc
    _ = ∑ x ∈ I.biUnion X, f (n - (incident col U x).card) :=
      sum_congr p.2.2.1.symm (fun _ _ => rfl)
    _ = _ := by
      rw [sum_biUnion p.2.2.2.1]
      exact sum_congr rfl fun i hi =>
        sum_congr rfl fun _ hx => congrArg f (p.deficit v pal nt hi hx n)

/-- Lemma 1, including the case of unused colours and arbitrary ambient budget `n`. -/
theorem weighted (sym : Symm col) (sp : Splits col U) (pal : Palette col U K)
    (nt : NoMono col U) {n : ℕ} (hK : K.card ≤ n) :
    ∑ x ∈ U, B (n - (incident col U x).card) ≤ B n := by
  induction n using Nat.strong_induction_on generalizing U K with
  | h n ih =>
    by_cases big : 2 ≤ U.card
    · obtain ⟨I, X, R, p, v, shape⟩ := sp.normalize sym big
      have size : R.card ≤ n := (card_le_card (p.used v pal)).trans hK
      have lower : n - R.card < n := by
        rcases shape with h | h <;> omega
      have rem : (K \ R).card ≤ n - R.card := by
        rw [card_sdiff_of_subset (p.used v pal)]
        omega
      rw [p.weight_decomposition v pal nt n B]
      calc
        _ ≤ ∑ _i ∈ I, B (n - R.card) := by
          apply sum_le_sum
          intro i hi
          have sub := p.block_subset hi
          exact ih _ lower (sp.restrict sub) (p.remove_base v pal nt hi) (nt.restrict sub) rem
        _ = I.card * B (n - R.card) := sum_const_nat fun _ _ => rfl
        _ ≤ B n := by
          rcases shape with ⟨hr, hi⟩ | ⟨hr, _⟩
          · rw [hi, hr]
            have e := B_double (n - 1)
            rwa [show n - 1 + 1 = n by omega] at e
          · have hi := (nt.restrict p.reps).two_colours p.reduced hr
            refine (Nat.mul_le_mul_right _ hi).trans ?_
            rw [hr, ← B_step, show n - 2 + 2 = n by omega]
    · by_cases hn : U.card = 0
      · simp [card_eq_zero.mp hn]
      · obtain ⟨x, rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
        simp [incident]

/-- Unweighted order bound with the cardinality of the actual palette. -/
theorem order_bound (sym : Symm col) (sp : Splits col U) (pal : Palette col U K)
    (nt : NoMono col U) : U.card ≤ B K.card := by
  have h := weighted sym sp pal nt (le_refl K.card)
  calc
    _ = ∑ _x ∈ U, (1 : ℕ) := by simp
    _ ≤ _ := (sum_le_sum (fun _ _ => B_positive _)).trans h

/-- At equality each vertex is incident to every available colour. -/
theorem full_incident (sym : Symm col) (sp : Splits col U) (pal : Palette col U K)
    (nt : NoMono col U) (eq : U.card = B K.card) {x : V} (hx : x ∈ U) :
    incident col U x = K := by
  apply eq_of_subset_of_card_le (pal.incident_subset hx)
  by_contra small
  have strict : 1 < B (K.card - (incident col U x).card) := by
    have h := B_positive (K.card - (incident col U x).card)
    by_contra h'
    have := B_eq_one (Nat.le_antisymm (Nat.le_of_not_gt h') h)
    omega
  have less : ∑ _y ∈ U, (1 : ℕ) < ∑ y ∈ U, B (K.card - (incident col U y).card) :=
    sum_lt_sum (fun _ _ => B_positive _) ⟨x, hx, strict⟩
  have bad := less.trans_le (weighted sym sp pal nt (le_refl K.card))
  simp [eq] at bad

end SixGallai

#print axioms SixGallai.NoMono.neighbours
#print axioms SixGallai.NoMono.two_colours
#print axioms SixGallai.Partition.external
#print axioms SixGallai.Partition.remove_base
#print axioms SixGallai.Partition.incident_union
#print axioms SixGallai.Partition.deficit
#print axioms SixGallai.Partition.weight_decomposition
#print axioms SixGallai.weighted
#print axioms SixGallai.order_bound
#print axioms SixGallai.full_incident
