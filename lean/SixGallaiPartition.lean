import SixGallaiBase

/-! Normalizing an arbitrary Gallai partition. A block with only one
external colour gives a cut. Otherwise every block sees both colours. -/
namespace SixGallai
open Finset
variable {V C : Type*} [DecidableEq V] {col : V → V → C}
  {U I A Z : Finset V} {X : V → Finset V} {K R : Finset C} {r : C}

theorem Partition.apart (p : Partition col U I X R) {i j x y : V}
    (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) (hx : x ∈ X i) (hy : y ∈ X j) :
    x ≠ y := by
  rintro rfl
  exact disjoint_left.mp (p.2.2.2.1 hi hj hij) hx hy

theorem Partition.other (p : Partition col U I X R) (i : V) : ∃ j ∈ I, i ≠ j := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp p.1
  by_cases h : i = a
  · exact ⟨b, hb, h ▸ hab⟩
  · exact ⟨a, ha, h⟩

theorem Partition.varies (p : Partition col U I X R)
    (nc : ¬ ∃ A Z r, Cut col U A Z r) {i : V} (hi : i ∈ I) (c : C) :
    ∃ j ∈ I, i ≠ j ∧ col i j ≠ c := by
  by_contra h
  apply nc
  obtain ⟨j, hj, hij⟩ := p.other i
  have rep := p.2.2.2.2.1
  have sub := p.block_subset hi
  have hjout : j ∉ X i := fun m => p.apart hi hj hij m (rep j hj) rfl
  refine ⟨X i, U \ X i, c, ⟨i, rep i hi⟩,
    ⟨j, mem_sdiff.mpr ⟨p.reps hj, hjout⟩⟩, disjoint_sdiff, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_sdiff]
    exact ⟨fun e => e.elim (fun a => sub a) And.left,
      fun hx => or_iff_not_imp_left.mpr (fun hn => ⟨hx, hn⟩)⟩
  · intro x hx y hy
    obtain ⟨hyu, hyo⟩ := mem_sdiff.mp hy
    rw [← p.2.2.1] at hyu
    obtain ⟨k, hk, hyk⟩ := mem_biUnion.mp hyu
    have hik : i ≠ k := fun he => hyo (he ▸ hyk)
    have e : col i k = c := by
      by_contra hne
      exact h ⟨k, hk, hik, hne⟩
    exact ((p.2.2.2.2.2 i hi k hk hik).2 x hx y hyk).trans e

theorem Partition.both (p : Partition col U I X R)
    (nc : ¬ ∃ A Z r, Cut col U A Z r) :
    R.card = 2 ∧ Sees col I R := by
  constructor
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp p.1
    obtain ⟨k, hk, hik, he⟩ := p.varies nc hi (col i j)
    exact Nat.le_antisymm p.2.1 (one_lt_card.mpr
      ⟨_, p.reduced i hi k hk hik, _, p.reduced i hi j hj hij, he⟩)
  · intro i hi c hc
    obtain ⟨j, hj, hij, hjc⟩ := p.varies nc hi c
    obtain ⟨k, hk, hik, hkj⟩ := p.varies nc hi (col i j)
    refine ⟨k, hk, hik, ?_⟩
    by_contra hkc
    exact (Nat.not_lt.mpr p.2.1) (two_lt_card.mpr
      ⟨_, p.reduced i hi k hk hik, _, p.reduced i hi j hj hij, c, hc, hkj, hkc, hjc⟩)

theorem Partition.used (p : Partition col U I X R) (v : Sees col I R)
    (pal : Palette col U K) : R ⊆ K := by
  obtain ⟨i, hi, _⟩ := one_lt_card.mp p.1
  intro c hc
  obtain ⟨j, hj, hij, e⟩ := v i hi c hc
  exact e ▸ pal i (p.reps hi) j (p.reps hj) hij

/-- Three representatives cannot all see two different colours. -/
theorem Partition.four_le (p : Partition col U I X R) (sym : Symm col)
    (v : Sees col I R) (two : R.card = 2) : 4 ≤ I.card := by
  classical
  obtain ⟨r, s, hrs, rfl⟩ := card_eq_two.mp two
  have hr : r ∈ ({r,s} : Finset C) := by simp
  have hs : s ∈ ({r,s} : Finset C) := by simp
  obtain ⟨i, hi, _⟩ := one_lt_card.mp p.1
  obtain ⟨j, hj, hij, er⟩ := v i hi r hr
  obtain ⟨k, hk, hik, es⟩ := v i hi s hs
  have hjk : j ≠ k := by
    rintro rfl
    exact hrs (er.symm.trans es)
  by_contra h
  have eq : ({i, j, k} : Finset V) = I := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩]
      omega
  obtain ⟨a, ha, hja, eja⟩ := v j hj s hs
  obtain ⟨b, hb, hkb, ekb⟩ := v k hk r hr
  rw [← eq] at ha hb
  simp only [mem_insert, mem_singleton] at ha hb
  have ak : a = k := by
    rcases ha with rfl | rfl | h'
    · exact False.elim (hrs (er.symm.trans ((sym _ _).trans eja)))
    · exact False.elim (hja rfl)
    · exact h'
  have bj : b = j := by
    rcases hb with rfl | h' | rfl
    · exact False.elim (hrs (ekb.symm.trans ((sym _ _).trans es)))
    · exact h'
    · exact False.elim (hkb rfl)
  subst a b
  exact hrs (ekb.symm.trans ((sym _ _).trans eja))

theorem Cut.binary (sym : Symm col) (cut : Cut col U A Z r) :
    ∃ I X R, Partition col U I X R ∧ Sees col I R ∧ R.card = 1 ∧ I.card = 2 := by
  obtain ⟨⟨a, ha⟩, ⟨z, hz⟩, dis, cov, cross⟩ := cut
  have az : a ≠ z := by
    rintro rfl
    exact disjoint_left.mp dis ha hz
  let X : V → Finset V := fun i => if i = a then A else Z
  have xa : X a = A := by simp [X]
  have xz : X z = Z := by simp [X, az.symm]
  have ar := cross a ha z hz
  have zr := (sym z a).trans ar
  refine ⟨{a,z}, X, {r}, ⟨(card_pair az).ge, by simp, ?_, ?_, ?_, ?_⟩,
    ?_, card_singleton _, card_pair az⟩
  · simp [biUnion_insert, xa, xz, cov]
  · intro i hi j hj hne
    change Disjoint (X i) (X j)
    simp only [mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact False.elim (hne rfl)
    · rwa [xa, xz]
    · rw [xz, xa]; exact dis.symm
    · exact False.elim (hne rfl)
  · simp [xa, xz, ha, hz]
  · intro i hi j hj hne
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact False.elim (hne rfl)
    · rw [ar, xa, xz]
      exact ⟨mem_singleton_self _, cross⟩
    · rw [zr, xz, xa]
      exact ⟨mem_singleton_self _, fun x hx y hy => (sym x y).trans (cross y hy x hx)⟩
    · exact False.elim (hne rfl)
  · intro i hi c hc
    obtain rfl := mem_singleton.mp hc
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨z, by simp, az, ar⟩
    · obtain rfl := mem_singleton.mp hi
      exact ⟨a, by simp, az.symm, zr⟩

theorem Splits.normalize (sp : Splits col U) (sym : Symm col) (hu : 2 ≤ U.card) :
    ∃ I X R, Partition col U I X R ∧ Sees col I R ∧
      ((R.card = 1 ∧ I.card = 2) ∨ (R.card = 2 ∧ 4 ≤ I.card)) := by
  by_cases h : ∃ A Z r, Cut col U A Z r
  · obtain ⟨A, Z, r, cut⟩ := h
    obtain ⟨I, X, R, p, v, sizes⟩ := cut.binary sym
    exact ⟨I, X, R, p, v, Or.inl sizes⟩
  · obtain ⟨I, X, R, p⟩ := sp U (Subset.refl _) hu
    obtain ⟨two, v⟩ := p.both h
    exact ⟨I, X, R, p, v, Or.inr ⟨two, p.four_le sym v two⟩⟩

end SixGallai

#print axioms SixGallai.Partition.apart
#print axioms SixGallai.Partition.other
#print axioms SixGallai.Partition.varies
#print axioms SixGallai.Partition.both
#print axioms SixGallai.Partition.used
#print axioms SixGallai.Partition.four_le
#print axioms SixGallai.Cut.binary
#print axioms SixGallai.Splits.normalize
