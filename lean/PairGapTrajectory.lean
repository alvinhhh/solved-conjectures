import PairGapComponents
import Mathlib.Data.Finset.Max

/-! Derive the two-man obstruction from partner motion along an elimination order. -/
namespace PairGap.Shrink
open Finset
open scoped Classical
noncomputable section
variable {M R C : Type*} (F : Shrink M R C)

/-- Only the local implications of a linear elimination history used below.
For a participant, the partner at the end of a later rotation cannot be the
partner at the beginning of an earlier rotation. -/
structure History (W : Type*) where
  time : R → ℕ
  distinct : Set.InjOn time F.labels
  prior : R → M → W
  next : R → M → W
  swap : ∀ x ∈ F.labels, ∀ u v, u ≠ v → F.part x = {u, v} → next x u = prior x v
  unchanged : ∀ x ∈ F.labels, ∀ y ∈ F.labels, time x < time y →
    ∀ u ∈ F.part x, u ∈ F.part y →
    (∀ z ∈ F.labels, time x < time z → time z < time y → u ∉ F.part z) →
    next x u = prior y u
  progress : ∀ x ∈ F.labels, ∀ y ∈ F.labels, time x < time y →
    ∀ u ∈ F.part x, u ∈ F.part y → next y u ≠ prior x u

theorem noReturn_of_history {W : Type*} (H : F.History W) : F.NoReturn := by
  intro s hs closed
  let t := F.labels.filter (fun x => F.part x = s)
  change t.card ≤ 1
  by_contra h
  obtain ⟨x, hx, first⟩ := t.exists_min_image H.time (card_pos.mp (by omega))
  have hc := card_erase_add_one hx
  obtain ⟨y, hy, second⟩ := (t.erase x).exists_min_image H.time (card_pos.mp (by omega))
  obtain ⟨hne, hy'⟩ := mem_erase.mp hy
  obtain ⟨xl, xp⟩ := mem_filter.mp hx
  obtain ⟨yl, yp⟩ := mem_filter.mp hy'
  have earlier : H.time x < H.time y := lt_of_le_of_ne (first y hy')
    (fun he => hne (H.distinct yl xl he.symm))
  obtain ⟨u, v, uv, e⟩ := card_eq_two.mp hs
  have xu : u ∈ F.part x := by simp [xp, e]
  have xv : v ∈ F.part x := by simp [xp, e]
  have yu : u ∈ F.part y := by simp [yp, e]
  have yv : v ∈ F.part y := by simp [yp, e]
  have middle : H.next x v = H.prior y v := by
    apply H.unchanged x xl y yl earlier v xv yv
    intro z hz xz zy vz
    have zx : z ≠ x := by intro eq; subst z; exact Nat.lt_irrefl _ xz
    have zt : z ∈ t := mem_filter.mpr ⟨hz, closed z hz v vz (by simp [e])⟩
    exact (not_le.mpr zy) (second z (mem_erase.mpr ⟨zx, zt⟩))
  apply H.progress x xl y yl earlier u xu yu
  calc
    _ = H.prior y v := H.swap y yl u v uv (yp.trans e)
    _ = H.next x v := middle.symm
    _ = H.prior x u := H.swap x xl v u uv.symm (by rw [xp, e, pair_comm])
end
end PairGap.Shrink

#print axioms PairGap.Shrink.History
#print axioms PairGap.Shrink.noReturn_of_history
