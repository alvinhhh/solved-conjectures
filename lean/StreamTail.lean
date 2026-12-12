import StreamWindow
import WeightedTail

/-! Count rare cells over the fixed partition before selecting a cell in
each sample. A different partition for each sample would not suffice. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
open scoped Classical

def gapSize (p : ℕ) := 1+3*p
def tailPower (p d : ℕ) := 16*gapSize p*p*(d+1)

variable {α : Type*} [Fintype α] [DecidableEq α] {z : α}
  {P : ℕ} [Fact P.Prime] {n d ℓ r : ℕ}

theorem coded_tail (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hp : n < P)
    (hr : n / width d ℓ ≤ 4 * gapSize (Fintype.card (Other z)) * r)
    (σ : ℕ → Grid z d P → ℕ)
    (hu : ∀ i < r, ∀ c, σ i c * width d ℓ + width d ℓ ≤ n)
    (hm : ∀ i j, i < j → j < r → ∀ c, σ i c < σ j c) :
    Weighted.HighTail r (tailPower (Fintype.card (Other z)) d)
      (fun i c => height n (σ i c * width d ℓ) ℓ hℓ c) := by
  intro t
  let C := width d ℓ
  let N := n / C
  let p := Fintype.card (Other z)
  let F := Fintype.card (Grid z d P)
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hℓ
  let M := univ.filter (fun i : Fin r × Grid z d P =>
    t < height n (σ i.1.val i.2 * C) ℓ hℓ i.2)
  let S := univ.filter (fun i : Fin N × Grid z d P => ¬Passes n (i.1.val*C) ℓ (2^t) i.2)
  have hl (i : Fin r) (c : Grid z d P) : σ i.val c < N := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    rw [Nat.succ_mul]
    exact hu _ i.isLt c
  let f : Fin r × Grid z d P → Fin N × Grid z d P :=
    fun i => (⟨σ i.1.val i.2,hl i.1 i.2⟩,i.2)
  have hmcard : M.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,high_misses hℓ i.2 (mem_filter.mp hi).2⟩
    · rintro ⟨i,c⟩ _ ⟨j,c'⟩ _ e
      obtain ⟨h₁,rfl⟩ := Prod.mk.inj e
      have he : σ i.val c = σ j.val c := congrArg Fin.val h₁
      have eq : i.val = j.val := by
        rcases lt_trichotomy i.val j.val with l|l|l
        · exact ((hm _ _ l j.isLt c).ne he).elim
        · exact l
        · exact ((hm _ _ l i.isLt c).ne he.symm).elim
      rw [Fin.ext eq]
  have bound (a : Fin N) :
      (univ.filter (fun c : Grid z d P => ¬ Passes n (a.val*C) ℓ (2^t) c)).card * 2^t ≤
        (p*(d+1)*2)*(2*F) := by
    have e := (Nat.le_div_iff_mul_le hc).mp (show a.val+1 ≤ n/C from a.isLt)
    rw [Nat.succ_mul] at e
    exact window_bound hℓ hd hp e (Nat.pow_pos (by decide)) z
  have hs : S.card * 2^t ≤ N * ((p*(d+1)*2)*(2*F)) := by
    unfold S
    rw [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type,sum_mul]
    calc
      _ ≤ ∑ _a : Fin N, (p*(d+1)*2)*(2*F) := by
        apply sum_le_sum
        intro a _
        simpa only [card_eq_sum_ones,sum_filter] using bound a
      _ = _ := by simp
  calc
    _ ≤ S.card * 2^t := Nat.mul_le_mul_right _ hmcard
    _ ≤ N * ((p*(d+1)*2)*(2*F)) := hs
    _ ≤ (4*gapSize p*r) * ((p*(d+1)*2)*(2*F)) := Nat.mul_le_mul_right _ hr
    _ = F * r * tailPower p d := by unfold tailPower; ring
    _ ≤ F * (r+1) * 2^tailPower p d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ r)) Nat.lt_two_pow_self.le

end BinomialRows.Stream

#print axioms BinomialRows.Stream.gapSize
#print axioms BinomialRows.Stream.tailPower
#print axioms BinomialRows.Stream.coded_tail
