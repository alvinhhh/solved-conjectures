import TightPeriod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! A weighted prime obstruction without Fourier analysis. Summing a cover
along one line bounds its multiplicity by one. -/

namespace TightCayley.Tiling

variable {D H : Type} [AddCommGroup H] [Fintype D]
    {a : D → H} {f : H → ℕ} {r p : ℕ}

def pad (a : D → H) (r : ℕ) : D ⊕ Fin r → H := Sum.elim a (fun _ => 0)

theorem pad_sum (a : D → H) (f : H → ℕ) (x : H) (r t : ℕ) :
    (∑ i, f (x + t • pad a r i)) = (∑ i, f (x + t • a i)) + r * f x := by
  rw [Fintype.sum_sum_type]
  simp only [pad,Sum.elim_inl,Sum.elim_inr,smul_zero,add_zero,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

theorem separation (h : Covers (pad a r) f r) (hp : p.Prime)
    (hi : Fintype.card D + r = p) (hr : 0 < r) (small : ∀ x, f x ≤ 1)
    {x : H} (hx : f x = 1) (s : D) {t : ℕ} (ht : 0 < t) (lt : t < p) :
    f (x + t • a s) = 0 := by
  have hc : Fintype.card (D ⊕ Fin r) = p := by
    rw [Fintype.card_sum,Fintype.card_fin,hi]
  have hz : ∃ i, pad a r i = 0 := ⟨.inr ⟨0,hr⟩,rfl⟩
  have e := h.dilate hp hc small hz ht lt x
  rw [pad_sum, hx, Nat.mul_one] at e
  have hle : f (x + t • a s) ≤ ∑ i, f (x + t • a i) :=
    Finset.single_le_sum (f := fun i => f (x + t • a i))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

theorem line_bound {u : H} (small : ∀ x, f x ≤ 1) (h : ∀ x : H, f x = 1 →
    ∀ t : ℕ, 0 < t → t < p → f (x + t • u) = 0) (y : H) :
    ∑ j : Fin p, f (y + j.val • u) ≤ 1 := by
  have unique {i j : Fin p} (hi : f (y + i.val • u) = 1)
      (hj : f (y + j.val • u) = 1) : j.val ≤ i.val := by
    by_contra bad
    have e := h _ hi (j.val-i.val) (by omega) (by omega)
    rw [add_assoc,← add_smul,Nat.add_sub_of_le (by omega : i.val ≤ j.val),hj] at e
    omega
  by_cases ha : ∃ i : Fin p, f (y + i.val • u) = 1
  · obtain ⟨i,hi⟩ := ha
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact small _
    · intro j _ ne
      have hj := small (y + j.val • u)
      by_contra hz
      have e : f (y + j.val • u) = 1 := by omega
      exact ne (Fin.ext (Nat.le_antisymm (unique hi e) (unique e hi)))
  · have z (i : Fin p) : f (y + i.val • u) = 0 := by
      have u1 := small (y + i.val • u)
      by_contra bad
      exact ha ⟨i,by omega⟩
    simp only [z,Finset.sum_const_zero,Nat.zero_le]

theorem weighted_prime [Nonempty D] (h : Covers (pad a r) f r) (hp : p.Prime)
    (hi : Fintype.card D + r = p) (hr : 0 < r) (small : ∀ x, f x ≤ 1) :
    r = 1 := by
  obtain ⟨s⟩ := ‹Nonempty D›
  have bound := line_bound (u := a s) (p := p) small
    (fun _ hx _ ht lt => separation h hp hi hr small hx s ht lt)
  have e : p * r ≤ p := calc
    _ = ∑ j : Fin p, ∑ i, f (j.val • a s + pad a r i) := by
      simp only [h _,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
    _ = ∑ i, ∑ j : Fin p, f (pad a r i + j.val • a s) := by
      rw [Finset.sum_comm]
      simp only [add_comm (_ • a s) (pad a r _)]
    _ ≤ ∑ _ : D ⊕ Fin r, (1 : ℕ) := Finset.sum_le_sum (fun i _ => bound _)
    _ = p := by simp [hi]
  have e' := (Nat.le_of_mul_le_mul_left (e.trans_eq (Nat.mul_one p).symm) hp.pos)
  omega

end TightCayley.Tiling
