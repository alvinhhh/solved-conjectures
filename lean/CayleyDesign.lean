import CayleyWords
import CayleyAlphabet
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Choose

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid

variable {n r : ℕ}

/-- Choose two distinct positions for each repeated value, in order of value. -/
theorem exists_design (f : Word (Fin n)) :
    ∃ a b : Fin (heavy f.val).card → Fin n, StrictMono (f.val ∘ a) ∧
      (∀ i, f.val (a i) = f.val (b i)) ∧ Function.Injective (Sum.elim a b) := by
  let e := (heavy f.val).orderEmbOfFin rfl
  have hex : ∀ i : Fin (heavy f.val).card, ∃ x y : Fin n,
      x ≠ y ∧ f.val x = e i ∧ f.val y = e i :=
    fun i => mem_heavy.mp ((heavy f.val).orderEmbOfFin_mem rfl i)
  choose a b hne ha hb using hex
  refine ⟨a, b, ?_, fun i => (ha i).trans (hb i).symm, Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    change f.val (a i) < f.val (a j)
    rw [ha i, ha j]
    exact e.strictMono hij
  · intro i j hij
    exact e.injective ((ha i).symm.trans ((congrArg f.val hij).trans (ha j)))
  · intro i j hij
    exact e.injective ((hb i).symm.trans ((congrArg f.val hij).trans (hb j)))
  · intro i j hij
    have h : i = j := e.injective ((ha i).symm.trans ((congrArg f.val hij).trans (hb j)))
    subst j
    exact hne i hij

abbrev Remaining (a b : Fin r → Fin n) :=
  {x : Fin n // x ∉ Set.range (Sum.elim a b)}

/-- Split an assignment into the chosen pairs and the unchosen positions. -/
def factor (a b : Fin r → Fin n) (h : Function.Injective (Sum.elim a b)) :
    (Fin n → Slot) ≃ (Fin r → Pair) × (Remaining a b → Slot) :=
  let positions : ((Fin r ⊕ Fin r) ⊕ Remaining a b) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective (Sum.elim a b) h) (Equiv.refl (Remaining a b))).trans
      (Equiv.sumCompl (· ∈ Set.range (Sum.elim a b)))
  let pairs : (Fin r ⊕ Fin r → Slot) ≃ (Fin r → Pair) :=
    (Equiv.sumArrowEquivProdArrow (Fin r) (Fin r) Slot).trans
      (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Slot) (fun _ => Slot)).symm
  (Equiv.arrowCongr positions.symm (Equiv.refl Slot)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin r ⊕ Fin r) (Remaining a b) Slot).trans
      (Equiv.prodCongr pairs (Equiv.refl (Remaining a b → Slot))))

@[simp] theorem factor_fst (a b : Fin r → Fin n) (h : Function.Injective (Sum.elim a b))
    (z : Fin n → Slot) :
    (factor a b h z).1 = fun i => (z (a i), z (b i)) := rfl

end CayleyAvoid
