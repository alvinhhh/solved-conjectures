import StreamEnds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find

/-! Fixed windows and their dyadic heights. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
open scoped Classical
variable {α : Type*} {z : α} {d n P a ℓ Z : ℕ}

def width (d ℓ : ℕ) := 2*(d+1)*ℓ
def win (a ℓ i : ℕ) := a + 2*i*ℓ

theorem win_end (a ℓ : ℕ) (i : Fin (d+1)) :
    win a ℓ i.val + ℓ ≤ a + width d ℓ := by
  have he := Nat.mul_le_mul_right ℓ (show 2*i.val+1 ≤ 2*(d+1) by omega)
  rw [Nat.add_mul,one_mul] at he
  unfold win width
  omega

variable [NeZero P]

def Passes (n a ℓ Z : ℕ) (c : Grid z d P) : Prop :=
  ∀ j : Other z, ∀ i : Fin (d+1), ∀ top : Bool, ∃ k : Fin ℓ,
    residues n (win a ℓ i.val) ℓ j k c ∈ zone P ℓ Z top

private theorem passes_exists (n a ℓ : ℕ) (hℓ : 0 < ℓ) (c : Grid z d P) :
    ∃ t : ℕ, Passes n a ℓ (2^t) c := by
  refine ⟨ℓ,fun _ _ _ => ⟨⟨0,hℓ⟩,zone_all _ _ Nat.lt_two_pow_self.le⟩⟩

def height (n a ℓ : ℕ) (hℓ : 0 < ℓ) (c : Grid z d P) : ℕ :=
  Nat.find (passes_exists n a ℓ hℓ c)

theorem height_spec (n a ℓ : ℕ) (hℓ : 0 < ℓ) (c : Grid z d P) :
    Passes n a ℓ (2^height n a ℓ hℓ c) c := Nat.find_spec (passes_exists n a ℓ hℓ c)

theorem high_misses (hℓ : 0 < ℓ) (c : Grid z d P) {t : ℕ} (hh : t < height n a ℓ hℓ c) :
    ¬ Passes n a ℓ (2^t) c := fun he => Nat.not_le_of_gt hh (Nat.find_min' _ he)

variable [Fintype α] [DecidableEq α]

theorem window_bound {P : ℕ} [Fact P.Prime] (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hp : n < P)
    (ha : a + width d ℓ ≤ n) (hZ : 0 < Z) (z : α) :
    (univ.filter (fun c : Grid z d P => ¬ Passes n a ℓ Z c)).card * Z ≤
      (Fintype.card (Other z) * (d+1) * 2) * (2 * Fintype.card (Grid z d P)) := by
  let I := (Other z × Fin (d+1)) × Bool
  let S (v : I) := univ.filter (fun c : Grid z d P =>
    ∀ k : Fin ℓ, residues n (win a ℓ v.1.2.val) ℓ v.1.1 k c ∉ zone P ℓ Z v.2)
  have sub : (univ.filter (fun c : Grid z d P => ¬ Passes n a ℓ Z c)) ⊆
      univ.biUnion S := by
    intro c hc
    have h := (mem_filter.mp hc).2
    unfold Passes at h
    push Not at h
    obtain ⟨j,i,b,g⟩ := h
    exact mem_biUnion.mpr ⟨((j,i),b),mem_univ _,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  have hb (v : I) : (S v).card * Z ≤ 2 * Fintype.card (Grid z d P) := by
    have he := (win_end a ℓ v.1.2).trans ha
    exact zone_missed v.2 hℓ (by omega) hZ (residues_mobile hd v.1.1 he hp)
  calc
    _ ≤ (∑ v, (S v).card) * Z :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ v, (S v).card * Z := sum_mul _ _ _
    _ ≤ ∑ _v : I, 2 * Fintype.card (Grid z d P) := sum_le_sum fun v _ => hb v
    _ = _ := by simp [I]

end BinomialRows.Stream

#print axioms BinomialRows.Stream.width
#print axioms BinomialRows.Stream.win
#print axioms BinomialRows.Stream.win_end
#print axioms BinomialRows.Stream.Passes
#print axioms BinomialRows.Stream.height
#print axioms BinomialRows.Stream.height_spec
#print axioms BinomialRows.Stream.high_misses
#print axioms BinomialRows.Stream.window_bound
