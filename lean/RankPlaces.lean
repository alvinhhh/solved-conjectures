import RankGrid

set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open RankCuts Finset

def spots (s : ℕ) (g : Zone) : Finset (Spot s) :=
  match g with
  | none => {none}
  | some none => univ.image (fun z : Fin (2*s) => some (.inr z))
  | some (some i) => univ.image (fun x : Fin (3*s) => some (.inl (i, x)))

theorem mem_spots {s : ℕ} (x : Spot s) (g : Zone) :
    x ∈ spots s g ↔ place x = g := by
  rcases x with _ | (⟨k, a⟩ | b) <;> rcases g with _ | (_ | i) <;>
    simp [spots, place, eq_comm]

theorem spots_pool (s : ℕ) : (spots s none).card = 1 := by
  exact card_singleton (none : Spot s)

theorem spots_ordinary (s : ℕ) (i : Column) :
    (spots s (some (some i))).card = 3*s := by
  have hin : Function.Injective (fun x : Fin (3*s) => (some (.inl (i, x)) : Spot s)) :=
    fun _ _ h => congrArg Prod.snd (Sum.inl.inj (Option.some.inj h))
  simp only [spots, card_image_of_injective univ hin, card_univ, Fintype.card_fin]

theorem spots_special (s : ℕ) : (spots s (some none)).card = 2*s := by
  have hin : Function.Injective (fun z : Fin (2*s) => (some (.inr z) : Spot s)) :=
    fun _ _ h => Sum.inr.inj (Option.some.inj h)
  simp only [spots, card_image_of_injective univ hin, card_univ, Fintype.card_fin]

theorem nonpool_row {s : ℕ} (X : Finset (Voter s)) (j : Row s)
    (h : ∀ v ∈ X, v.1 = j ∧ zone v ≠ none) : X.card ≤ 29*s := by
  have hin : Set.InjOn Prod.snd (X : Set (Voter s)) := by
    intro v hv w hw he
    exact Prod.ext ((h v hv).1.trans (h w hw).1.symm) he
  have hout : none ∉ X.image Prod.snd := by
    intro hm
    obtain ⟨v, hv, he⟩ := mem_image.mp hm
    exact (h v hv).2 (congrArg place he)
  have hc := card_le_univ (insert none (X.image Prod.snd))
  rw [card_insert_of_notMem hout, card_image_iff.mpr hin, spot_card, quota] at hc
  exact Nat.le_of_succ_le_succ hc

end RankElection
