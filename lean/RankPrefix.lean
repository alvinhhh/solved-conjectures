import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

namespace RankElection

theorem extend_prefix {C : Type} [Fintype C] {d : ℕ} (f : Fin d → C)
    (hf : Function.Injective f) :
    ∃ e : C ≃ Fin (Fintype.card C), (∀ i, (e (f i)).val = i.val) ∧
      ∀ r : ℕ, r ≤ d → ∀ x : C, (e x).val < r ↔ ∃ i : Fin d, i.val < r ∧ f i = x := by
  classical
  have hd : d ≤ Fintype.card C := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  let b := Fintype.equivFin C
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (b ∘ f) (Fin.castLEEmb hd)
    (b.injective.comp hf) (Fin.castLEEmb hd).injective
  let e := b.trans σ
  have hslot (i : Fin d) : (e (f i)).val = i.val := congrArg Fin.val (hσ i)
  refine ⟨e, hslot, ?_⟩
  intro r hr x
  constructor
  · intro hx
    let i : Fin d := ⟨(e x).val, Nat.lt_of_lt_of_le hx hr⟩
    exact ⟨i, hx, e.injective (Fin.ext (hslot i))⟩
  · rintro ⟨i, hi, rfl⟩
    rw [hslot]
    exact hi

end RankElection
