import ColourAnswer
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
A finite enumeration version of the characterization. A closed set of
colourings containing a source contains every point reached from that
source. Conversely the reachable set is itself closed.
-/

namespace ColourPatch

variable {V : Type} {G : SimpleGraph V}

section
variable {U C : Type} [Fintype U] [DecidableEq C]

def NoCut (G : SimpleGraph V) (p : U → V) (C : Type) [DecidableEq C] : Prop :=
  (∃ g : U → C, Proper G p g ∧ Spare g) →
    ∀ (f g : U → C), Proper G p f → Proper G p g →
      ∀ S : Finset (U → C), f ∈ S → (∀ a b, a ∈ S → Move G p a b → b ∈ S) → g ∈ S

theorem no_cut_iff [Fintype C] {p : U → V} :
    NoCut G p C ↔ Connected G p C := by
  classical
  constructor
  · intro h hs f g hf hg
    let S := Finset.univ.filter fun a => Walk G p f a
    have mem (a : U → C) : a ∈ S ↔ Walk G p f a := by simp [S]
    exact (mem g).mp (h hs f g hf hg S ((mem f).mpr .refl)
      (fun a b ha hm => (mem b).mpr (.tail ((mem a).mp ha) hm)))
  · intro h hs f g hf hg S hmem hclosed
    have travel (a : U → C) (ha : Walk G p f a) : a ∈ S := by
      induction ha with
      | refl => exact hmem
      | tail _ step ih => exact hclosed _ _ ih step
    exact travel g (h hs f g hf hg)

end

variable [Fintype V]

def FiniteCheck (G : SimpleGraph V) (B : ℕ) : Prop :=
  ∀ (m : Fin (B + 1)) (u : Fin (Fintype.card V * B + 1)) (p : Fin u.val → V),
    Function.Surjective p → NoCut G p (Fin m.val)

theorem check_iff (G : SimpleGraph V) :
    FiniteCheck G (cutoff (Fintype.card V)) ↔ Recolourable G := by
  rw [finite_characterization]
  unfold FiniteCheck FiniteTest
  simp only [no_cut_iff]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

section
variable {U C : Type} [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C]

private def properDec (p : U → V) (f : U → C) : Decidable (Proper G p f) := by
  unfold Proper
  infer_instance

private def noCutDec (p : U → V) (C : Type) [Fintype C] [DecidableEq C] :
    Decidable (NoCut G p C) := by
  letI hp : DecidablePred (Proper G p (C := C)) := properDec G p
  letI hm : DecidableRel (Move G p (C := C)) := by
    intro a b
    unfold Move
    infer_instance
  letI hw : Decidable (∃ g : U → C, Proper G p g ∧ Spare g) := by
    unfold Spare
    infer_instance
  letI hs (f g : U → C) : Decidable (∀ S : Finset (U → C), f ∈ S →
      (∀ a b, a ∈ S → Move G p a b → b ∈ S) → g ∈ S) := by
    refine @Fintype.decidableForallFintype _ _ (fun S => ?_) _
    infer_instance
  unfold NoCut
  infer_instance

end

def check_decidable (B : ℕ) : Decidable (FiniteCheck G B) := by
  unfold FiniteCheck
  refine @Fintype.decidableForallFintype _ _ (fun m => ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun u => ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun p => ?_) _
  letI := noCutDec G p (Fin m.val)
  unfold Function.Surjective
  infer_instance

/-- A finite decision procedure. Its enumeration is deliberately exhaustive. -/
def checkBase : Bool :=
  @decide (FiniteCheck G (cutoff (Fintype.card V))) (check_decidable G _)

theorem checkBase_correct : checkBase G = true ↔ Recolourable G := by
  unfold checkBase
  rw [← check_iff]
  exact @decide_eq_true_iff _ (check_decidable G _)

end ColourPatch
