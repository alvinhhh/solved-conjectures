import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

theorem replace_part (s : Scores) (exh : Exhaust s) (a b e : ℕ) (Q : List ℕ) (R : Parts)
    (ha : 0 < a) (hb : 0 < b) (hmem : b ∈ Q) (good : Good ((Q : Parts) + R))
    (hne : R ≠ 0) (bal : ((a-1 : ℕ) : ℤ) + (delta Q e).sum = -1) :
    s.A (a ::ₘ (((Q.erase b : List ℕ) : Parts) + R)) (b-1) ≤
      Q.length + e - 1 + s.B R 0 := by
  have hp : Q.Perm (b :: Q.erase b) := List.perm_cons_erase hmem
  rw [Multiset.coe_eq_coe.mpr hp, ← Multiset.cons_coe, Multiset.cons_add] at good
  have hg : Good (((a :: Q.erase b : List ℕ) : Parts) + R) := by
    rw [← Multiset.cons_coe, Multiset.cons_add]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact good x (Multiset.mem_cons_of_mem hx)
  have perm_delta : ∀ {xs ys : List ℕ}, xs.Perm ys → (delta xs e).Perm (delta ys e) := by
    intro xs ys h
    induction h with
    | nil => exact List.Perm.refl _
    | cons r _ ih => exact List.Perm.cons ((r : ℤ) - 2) ih
    | swap r t xs => exact List.Perm.swap ((r : ℤ) - 2) ((t : ℤ) - 2) (delta xs e)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hbal : ((b-1 : ℕ) : ℤ) + (delta (a :: Q.erase b) e).sum = -1 := by
    rw [(perm_delta hp).sum_eq] at bal
    change ((a-1 : ℕ) : ℤ) + (((b : ℤ) - 2) :: delta (Q.erase b) e).sum = -1 at bal
    change ((b-1 : ℕ) : ℤ) + (((a : ℤ) - 2) :: delta (Q.erase b) e).sum = -1
    rw [List.sum_cons] at bal ⊢
    omega
  have h := exh (a :: Q.erase b) e (b-1) R hg hne hbal
  rw [← Multiset.cons_coe, Multiset.cons_add] at h
  rw [hp.length_eq]
  exact h

end BobGame
