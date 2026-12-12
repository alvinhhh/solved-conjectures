import SwitchStable
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

noncomputable section
open Classical
open scoped BigOperators

namespace RankKernel

private theorem phelps_sum_lower (q k : ℕ) (hq : 3 ≤ q) (hk : 1 ≤ k) :
    3 * k ≤ (∑ i ∈ Finset.range k, q ^ i) + 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      simp
    · have hk' : 1 ≤ k := by omega
      have hi := ih hk'
      have hp : 3 ≤ q ^ k := by
        calc
          3 ≤ q := hq
          _ = q ^ 1 := by simp
          _ ≤ q ^ k := Nat.pow_le_pow_of_le (by omega) hk'
      rw [Finset.sum_range_succ]
      omega

/-- The PV2002 support bound is strictly less than one q-th of the linear code. -/
theorem phelps_loss_bound (q m n : ℕ) (hq : 3 ≤ q) (hm : 4 ≤ m)
    (hn : n = ∑ i ∈ Finset.range m, q ^ i) :
    q * (m * q ^ (q ^ (m - 1) - 1)) < q ^ (n - m) := by
  have hq1 : 1 < q := by omega
  have hq0 : 0 < q := by omega
  have hm1 : m = (m - 1) + 1 := by omega
  have hsum := phelps_sum_lower q (m - 1) hq (by omega)
  have hn' : n = (∑ i ∈ Finset.range (m - 1), q ^ i) + q ^ (m - 1) := by
    rw [hn]
    conv_lhs => rw [hm1, Finset.sum_range_succ]
  have hp : 0 < q ^ (m - 1) := Nat.pow_pos hq0
  have hgap : (q ^ (m - 1) - 1) + m ≤ n - m := by omega
  have hsmall : m < q ^ (m - 1) := by
    have h := Nat.lt_pow_self (n := m - 2) hq1
    have he : m - 1 = (m - 2) + 1 := by omega
    rw [he, pow_succ]
    nlinarith
  calc
    q * (m * q ^ (q ^ (m - 1) - 1)) =
        (q ^ (q ^ (m - 1) - 1)) * (q * m) := by ring
    _ < (q ^ (q ^ (m - 1) - 1)) * (q * q ^ (m - 1)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsmall hq0)
        (Nat.pow_pos hq0)
    _ = q ^ ((q ^ (m - 1) - 1) + m) := by
      rw [pow_add, ← pow_succ', ← hm1]
    _ ≤ q ^ (n - m) := Nat.pow_le_pow_of_le hq1 hgap

variable {F J : Type} [Field F] [Fintype F] [Fintype J]

/-- A direct cardinal-loss form of the PV2002 corollary. -/
theorem phelps_rank_of_loss (H : Submodule F (J → F)) (C : Set (J → F))
    (m : ℕ) (hq : 3 ≤ Fintype.card F) (hm : 4 ≤ m)
    (hn : Fintype.card J = ∑ i ∈ Finset.range m, Fintype.card F ^ i)
    (hp : Perfect (H : Set (J → F)))
    (hH : Nat.card H = Fintype.card F ^ (Fintype.card J - m))
    (hloss : Nat.card (↥((H : Set (J → F)) \ C)) ≤
      m * Fintype.card F ^ (Fintype.card F ^ (m - 1) - 1))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    Module.finrank F (affineSpan F C).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' C)).direction := by
  have hbound := phelps_loss_bound (Fintype.card F) m (Fintype.card J) hq hm hn
  have hsum := phelps_sum_lower (Fintype.card F) m hq (by omega)
  have hn2 : 2 ≤ Fintype.card J := by omega
  have hpart : Nat.card (↥(C ∩ (H : Set (J → F)))) +
      Nat.card (↥((H : Set (J → F)) \ C)) = Nat.card H := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (H : Set (J → F)) C
    rw [Set.inter_comm] at h
    have he : Nat.card (↥(H : Set (J → F))) = Nat.card H :=
      Nat.card_congr {
        toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (show Nat.card (↥(C ∩ (H : Set (J → F)))) +
      Nat.card (↥((H : Set (J → F)) \ C)) =
      Nat.card (↥(H : Set (J → F))) from h).trans he
  have hl := Nat.mul_le_mul_left (Fintype.card F) hloss
  rw [← hH] at hbound
  apply small_switch H C hp (by omega) hn2 _ σ π
  have hsub : Fintype.card F - 2 + 2 = Fintype.card F := by omega
  nlinarith

/-- PV2002: deleting words only within at most m finite components, each of
size at most q^(q^(m-1)-1), cannot lower affine rank under any relabeling.
The components need not be disjoint, lie in H, or be wholly deleted. -/
theorem phelps_rank {I : Type} (H : Submodule F (J → F)) (C : Set (J → F))
    (m : ℕ) (hq : 3 ≤ Fintype.card F) (hm : 4 ≤ m)
    (hn : Fintype.card J = ∑ i ∈ Finset.range m, Fintype.card F ^ i)
    (hp : Perfect (H : Set (J → F)))
    (hH : Nat.card H = Fintype.card F ^ (Fintype.card J - m))
    (s : Finset I) (S : I → Finset (J → F)) (hs : s.card ≤ m)
    (hS : ∀ i ∈ s, (S i).card ≤
      Fintype.card F ^ (Fintype.card F ^ (m - 1) - 1))
    (hkeep : (H : Set (J → F)) \ (↑(s.biUnion S) : Set (J → F)) ⊆ C)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    Module.finrank F (affineSpan F C).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' C)).direction := by
  apply phelps_rank_of_loss H C m hq hm hn hp hH _ σ π
  have hsub : (H : Set (J → F)) \ C ⊆ (↑(s.biUnion S) : Set (J → F)) := by
    intro x hx
    by_contra hnot
    exact hx.2 (hkeep ⟨hx.1, hnot⟩)
  calc
    Nat.card (↥((H : Set (J → F)) \ C)) ≤
        Nat.card (↥(↑(s.biUnion S) : Set (J → F))) := Set.ncard_le_ncard hsub
    _ = (s.biUnion S).card := by simp [Nat.card_eq_fintype_card]
    _ ≤ s.card * Fintype.card F ^ (Fintype.card F ^ (m - 1) - 1) :=
      Finset.card_biUnion_le_card_mul s S _ hS
    _ ≤ m * Fintype.card F ^ (Fintype.card F ^ (m - 1) - 1) :=
      Nat.mul_le_mul_right _ hs

end RankKernel
