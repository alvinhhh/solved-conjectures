import StreamMoves
import Mathlib.Data.Fintype.Card

/-! Images close to either end of the residue interval. The upper
test measures the distance from P and does not wrap around to zero. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
variable {P ℓ Z : ℕ}

def edge (top : Bool) (x : ZMod P) : ℕ := if top then P-x.val else x.val
def zone (P : ℕ) [NeZero P] (ℓ Z : ℕ) (top : Bool) : Finset (ZMod P) :=
  univ.filter fun x => edge top x * ℓ ≤ P*Z

variable [NeZero P]

theorem mem_zone (top : Bool) (x : ZMod P) :
    x ∈ zone P ℓ Z top ↔ edge top x * ℓ ≤ P*Z := by simp [zone]

theorem zone_all (top : Bool) (x : ZMod P) (hz : ℓ ≤ Z) :
    x ∈ zone P ℓ Z top := by
  apply (mem_zone top x).mpr
  exact Nat.mul_le_mul (by unfold edge; have := x.val_lt; split <;> omega) hz

theorem zone_size (top : Bool) (hℓ : 0 < ℓ) (hp : ℓ ≤ P) (hz : 0 < Z) (hs : Z < ℓ) :
    P*Z ≤ 2 * (ℓ * (zone P ℓ Z top).card) := by
  let L := P*Z / ℓ
  have hl : L*ℓ ≤ P*Z := Nat.div_mul_le_self _ _
  have hf : L ≤ P := Nat.le_of_mul_le_mul_right
    (hl.trans (Nat.mul_le_mul_left P hs.le)) hℓ
  have hpz := Nat.le_mul_of_pos_right P hz
  have hu : 1 ≤ L := (Nat.le_div_iff_mul_le hℓ).mpr (by simpa using hp.trans hpz)
  let y (i : Fin L) := if top then P-1-i.val else i.val
  have hval (i : Fin L) : ((y i : ℕ) : ZMod P).val = y i :=
    ZMod.val_natCast_of_lt (by unfold y; split <;> omega)
  have good (i : Fin L) : ((y i : ℕ) : ZMod P) ∈ zone P ℓ Z top := by
    apply (mem_zone _ _).mpr
    apply le_trans _ hl
    apply Nat.mul_le_mul_right
    rw [edge,hval]
    unfold y
    cases top <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  let f (i : Fin L) : ↥(zone P ℓ Z top) := ⟨y i,good i⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : ((y i : ℕ) : ZMod P).val = ((y j : ℕ) : ZMod P).val :=
      congrArg (fun x => x.val.val) e
    rw [hval,hval] at h
    apply Fin.ext
    unfold y at h
    split at h <;> omega
  have hsize : L ≤ (zone P ℓ Z top).card := by
    simpa using Fintype.card_le_of_injective f inj
  have hdiv : P*Z < ℓ*(L+1) := by
    unfold L
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (P*Z) ℓ
    have := Nat.mod_lt (P*Z) hℓ
    omega
  rw [← Nat.mul_assoc, Nat.mul_comm 2 ℓ,Nat.mul_assoc]
  exact hdiv.le.trans (Nat.mul_le_mul_left _ (by omega))

theorem zone_missed {Ω : Type*} [Fintype Ω] (top : Bool)
    (hℓ : 0 < ℓ) (hp : ℓ ≤ P) (hz : 0 < Z) {u : Fin ℓ → Ω → ZMod P}
    (h : PairMoves u) :
    (univ.filter fun x => ∀ i, u i x ∉ zone P ℓ Z top).card * Z ≤
      2 * Fintype.card Ω := by
  by_cases hs : Z < ℓ
  · have hq := zone_size top hℓ hp hz hs
    have hpz := Nat.mul_pos (NeZero.pos P) hz
    have hh := h.missed (zone P ℓ Z top) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin,ZMod.card] at hh
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos P)
    let M := (univ.filter fun x => ∀ i, u i x ∉ zone P ℓ Z top).card
    have he := Nat.mul_le_mul_left M hq
    calc
      _ = M * (P*Z) := by change P*(M*Z) = _; ac_rfl
      _ ≤ M * (2 * (ℓ * (zone P ℓ Z top).card)) := he
      _ = 2 * (M * (ℓ * (zone P ℓ Z top).card)) := by ac_rfl
      _ ≤ 2 * (Fintype.card Ω * P) := by
        apply Nat.mul_le_mul_left
        refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) hh
        intro x hx
        simp only [mem_filter] at hx ⊢
        exact hx
      _ = _ := by ac_rfl
  · have e : (univ.filter fun x => ∀ i, u i x ∉ zone P ℓ Z top) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => (mem_filter.mp hx).2 ⟨0,hℓ⟩ (zone_all _ _ (by omega))
    rw [e,card_empty,zero_mul]
    omega

end BinomialRows.Stream

#print axioms BinomialRows.Stream.edge
#print axioms BinomialRows.Stream.zone
#print axioms BinomialRows.Stream.mem_zone
#print axioms BinomialRows.Stream.zone_all
#print axioms BinomialRows.Stream.zone_size
#print axioms BinomialRows.Stream.zone_missed
