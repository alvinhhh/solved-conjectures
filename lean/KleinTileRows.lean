import KleinTileTable

/-! Row orthogonality at horizontal differences fixes the mass on
every translate of every generator. -/

namespace KleinTile

variable {V I Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype I]
    (P : Geometry V I) (S : Finset (V × Y))

def Rows : Prop := ∀ z ∈ P.Z, (∑ p ∈ S, P.eval p.1 z) = 0

theorem uniform (size : S.card = 64) (rows : Rows P S) (v : V) (i : I) :
    (∑ z ∈ P.block i, mass S (v+z)) = 8 := by
  have hz : (∑ z ∈ (P.block i).erase 0, P.eval v z * ∑ p ∈ S, P.eval p.1 z) = 0 :=
    Finset.sum_eq_zero (fun z hm => by rw [rows z (P.inside i hm),mul_zero])
  have e := mass_block P S i v
  rw [← Finset.sum_erase_add _ (fun z => P.eval v z * ∑ p ∈ S, P.eval p.1 z) (P.contains i),hz] at e
  simp only [P.origin, Finset.sum_const, nsmul_eq_mul, size, Nat.cast_ofNat] at e
  omega

theorem uniform_away (size : S.card = 64) (rows : Rows P S) (v : V) (i : I) :
    (∑ z ∈ P.Z, if z ∈ P.block i then mass S (v+z) else 0) =
    8 - mass S v := by
  have trim : P.Z.filter (fun z => z ∈ P.block i) = (P.block i).erase 0 := by
    ext z
    rw [Finset.mem_filter,Finset.mem_erase]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨P.inside i (Finset.mem_erase.mpr h),h.2⟩⟩
    rintro rfl
    exact P.nonzero h.1
  have e := uniform P S size rows v i
  rw [← Finset.sum_erase_add _ _ (P.contains i),add_zero] at e
  rw [← Finset.sum_filter,trim]
  omega


end KleinTile
