import WindowMerge
import Mathlib.SetTheory.Cardinal.Finite

/-!
A packing is a permutation with the prescribed comparisons on each window.
Restricting to a prefix and the final pair of windows is surjective. Equality
in the resulting cardinality bound is equivalent to injectivity of this map.
-/

namespace PackingCutoff

def Admissible (m r : ℕ) (π : Perm (m+r)) : Prop :=
  ∀ x < m, ∀ y < m, rank π x < rank π y ↔ rank π (r+x) < rank π (r+y)

def Fits (m r : ℕ) (π : Perm (m+r)) (j : ℕ) (w : Perm (m+j*r)) : Prop :=
  ∀ i < j, Agrees w (i*r) π

abbrev Packs (m r : ℕ) (π : Perm (m+r)) (j : ℕ) :=
  {w : Perm (m+j*r) // Fits m r π j w}

noncomputable def N (m r : ℕ) (π : Perm (m+r)) (j : ℕ) : ℕ :=
  Nat.card (Packs m r π j)

variable {m r j : ℕ} {π : Perm (m+r)}

theorem N_one (m r : ℕ) (π : Perm (m+r)) : N m r π 1 = 1 := by
  have he : m+1*r = m+r := by rw [one_mul]
  obtain ⟨p,hp⟩ := standardize (m+1*r) (rank π)
    (fun x hx y hy h => rank_inj π (by omega : x < m+r) (by omega : y < m+r) h)
  have hw : Fits m r π 1 p := by
    intro i hi x hx y hy
    obtain rfl : i = 0 := by omega
    rw [zero_mul, zero_add, zero_add]
    exact hp x (by omega) y (by omega)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨p, hw⟩, ?_⟩
  intro w
  apply Subtype.ext
  apply perm_ext
  intro x hx y hy
  have h := w.property 0 (by omega) x (by omega) y (by omega)
  rw [zero_mul, zero_add, zero_add] at h
  exact h.trans (hp x hx y hy).symm

private theorem block_bound (m r : ℕ) {a b j : ℕ} (h : a+b ≤ j) :
    a*r + (m+b*r) ≤ m+j*r := by
  have h' := Nat.mul_le_mul_right r h
  rw [Nat.add_mul] at h'
  omega

/-- The consecutive b windows starting at window a, numbered from zero. -/
noncomputable def subpack (w : Packs m r π j) (a b : ℕ) (h : a+b ≤ j) :
    Packs m r π b := by
  refine ⟨restrict w.val (a*r) (m+b*r) (block_bound m r h), ?_⟩
  intro i hi x hx y hy
  have hb : i*r + (m+r) ≤ m+b*r := by
    simpa only [one_mul] using block_bound m r (a := i) (b := 1) (j := b) hi
  have h₁ := restrict_agrees w.val (a*r) (m+b*r) (block_bound m r h)
    (i*r+x) (by omega) (i*r+y) (by omega)
  have h₂ := w.property (a+i) (by omega) x hx y hy
  rw [Nat.add_mul, Nat.add_assoc, Nat.add_assoc (a*r) (i*r) y] at h₂
  exact h₁.symm.trans h₂

theorem subpack_eq_iff (w : Packs m r π j) (a b : ℕ) (h : a+b ≤ j)
    (u : Packs m r π b) :
    subpack w a b h = u ↔ Agrees w.val (a*r) u.val := by
  rw [Subtype.ext_iff]
  exact restrict_eq_iff _ _ (block_bound m r h) _

/-- Restriction to the first j windows and to the final two, meeting
in their common copy of the pattern. -/
noncomputable def split (m r : ℕ) (π : Perm (m+r)) (j : ℕ) (hj : 2 ≤ j)
    (w : Packs m r π (j+1)) : Packs m r π j × Packs m r π 2 :=
  (subpack w 0 j (by omega), subpack w (j-1) 2 (by omega))

private theorem shift_eq (r j : ℕ) (hj : 1 ≤ j) :
    (j-1)*r + r = j*r := by
  rw [← Nat.succ_mul, show (j-1).succ = j by omega]

theorem split_surjective (m r : ℕ) (π : Perm (m+r)) (j : ℕ) (hj : 2 ≤ j) :
    Function.Surjective (split m r π j hj) := by
  rintro ⟨u,v⟩
  have hs := shift_eq r j (by omega)
  have hlen : m+(j+1)*r = (j-1)*r + (m+2*r) := by
    rw [Nat.succ_mul, two_mul]
    omega
  have hc : Compatible u.val ((j-1)*r) v.val := by
    intro x hx y hy
    have hL := u.property (j-1) (by omega) x (by omega) y (by omega)
    have hR := v.property 0 (by omega) x (by omega) y (by omega)
    rw [zero_mul, zero_add, zero_add] at hR
    exact hL.trans hR.symm
  obtain ⟨p,hp,hq⟩ := merge_orders u.val ((j-1)*r) v.val (by omega)
    (by rw [Nat.succ_mul]; omega) hlen hc
  have hw : Fits m r π (j+1) p := by
    intro i hi
    by_cases hij : i < j
    · have bound : i*r + (m+r) ≤ m+j*r := by
        simpa only [one_mul] using block_bound m r (a := i) (b := 1) (j := j) hij
      simpa only [zero_add] using hp.trans (u.property i hij) bound
    · obtain rfl : i = j := by omega
      have h := hq.trans (v.property 1 (by omega)) (by rw [one_mul, two_mul]; omega)
      rw [one_mul, hs] at h
      exact h
  refine ⟨⟨p,hw⟩, Prod.ext ?_ ?_⟩
  · exact (subpack_eq_iff ⟨p,hw⟩ 0 j (by omega) u).mpr (by rw [zero_mul]; exact hp)
  · exact (subpack_eq_iff ⟨p,hw⟩ (j-1) 2 (by omega) v).mpr hq

theorem pair_exists (ha : Admissible m r π) : Nonempty (Packs m r π 2) := by
  have hc : Compatible π r π := by
    intro x hx y hy
    exact (ha x (by omega) y (by omega)).symm
  obtain ⟨w,hl,hr⟩ := merge_orders (n := m+2*r) π r π (by omega)
    (by rw [two_mul]; omega) (by rw [two_mul]; omega) hc
  refine ⟨⟨w, ?_⟩⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [zero_mul]
    exact hl
  · rw [one_mul]
    exact hr

theorem successive_bound (m r : ℕ) (π : Perm (m+r)) (j : ℕ) (hj : 2 ≤ j) :
    N m r π j * N m r π 2 ≤ N m r π (j+1) := by
  have h := Nat.card_le_card_of_surjective _ (split_surjective m r π j hj)
  rw [Nat.card_prod] at h
  exact h

theorem successive_equality (m r : ℕ) (π : Perm (m+r)) (j : ℕ) (hj : 2 ≤ j) :
    N m r π (j+1) = N m r π j * N m r π 2 ↔
      Function.Injective (split m r π j hj) := by
  have hs := split_surjective m r π j hj
  unfold N
  rw [← Nat.card_prod]
  exact ⟨fun h => ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,h⟩).1,
    fun hi => Nat.card_eq_of_bijective _ ⟨hi,hs⟩⟩

end PackingCutoff

#print axioms PackingCutoff.N_one
#print axioms PackingCutoff.subpack_eq_iff
#print axioms PackingCutoff.split_surjective
#print axioms PackingCutoff.pair_exists
#print axioms PackingCutoff.successive_bound
#print axioms PackingCutoff.successive_equality
