import CayleyLayers
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Two independent coordinate changes can share a single quadratic coordinate. -/

namespace CartesianCayley

variable {K V W : Type*} [Field K]

theorem decode {x y u v : K} (ht : (2 : K) ≠ 0) (hne : x ≠ y)
    (hd : x - y = u - v) (hs : x ^ 2 - y ^ 2 = u ^ 2 - v ^ 2) :
    x = u ∧ y = v := by
  have hadd : x + y = u + v := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    calc
      (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      _ = u ^ 2 - v ^ 2 := hs
      _ = (x - y) * (u + v) := by rw [hd]; ring
  exact ⟨mul_left_cancel₀ ht (by linear_combination hd + hadd),
    mul_left_cancel₀ ht (by linear_combination hadd - hd)⟩

/-- The third component carries information from both factors. -/
def label (f : V → K) (g : W → K) (x : V × W) : K × K × K :=
  (f x.1, g x.2, (f x.1)^2 + (g x.2)^2)

theorem injective {f : V → K} {g : W → K}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (label f g) := by
  intro x y h
  exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg (fun t => t.2.1) h))

def adj (E : V → V → Prop) (F : W → W → Prop) (x y : V × W) : Prop :=
  (x.2 = y.2 ∧ E x.1 y.1) ∨ (x.1 = y.1 ∧ F x.2 y.2)

theorem transfer {f : V → K} {g : W → K} {E : V → V → Prop} {F : W → W → Prop}
    (ht : (2 : K) ≠ 0) (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ u, ¬ E u u) (hh : ∀ u, ¬ F u u)
    {x y a b : V × W} (h : adj E F x y)
    (hc : label f g x - label f g y = label f g a - label f g b) : adj E F a b := by
  have h₁ : f x.1 - f y.1 = f a.1 - f b.1 := congrArg Prod.fst hc
  have h₂ : g x.2 - g y.2 = g a.2 - g b.2 := congrArg (fun t => t.2.1) hc
  have h₃ : (f x.1)^2 + (g x.2)^2 - ((f y.1)^2 + (g y.2)^2) =
      (f a.1)^2 + (g a.2)^2 - ((f b.1)^2 + (g b.2)^2) := congrArg (fun t => t.2.2) hc
  rcases h with ⟨hxy, hE⟩ | ⟨hxy, hF⟩
  · rw [hxy, sub_self] at h₂
    have hab := hg (sub_eq_zero.mp h₂.symm)
    rw [hxy, hab] at h₃
    have hn : f x.1 ≠ f y.1 := fun hz => he _ (hf hz ▸ hE : E y.1 y.1)
    obtain ⟨h₄, h₅⟩ := decode ht hn h₁ (by linear_combination h₃)
    exact Or.inl ⟨hab, by rwa [← hf h₄, ← hf h₅]⟩
  · rw [hxy, sub_self] at h₁
    have hab := hf (sub_eq_zero.mp h₁.symm)
    rw [hxy, hab] at h₃
    have hn : g x.2 ≠ g y.2 := fun hz => hh _ (hg hz ▸ hF : F y.2 y.2)
    obtain ⟨h₄, h₅⟩ := decode ht hn h₂ (by linear_combination h₃)
    exact Or.inr ⟨hab, by rwa [← hg h₄, ← hg h₅]⟩

/-- A common labeling and a symmetric set avoiding zero realize the full Cartesian product. -/
theorem induced {f : V → K} {g : W → K} {E : V → V → Prop} {F : W → W → Prop}
    (ht : (2 : K) ≠ 0) (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ u, ¬ E u u) (hh : ∀ u, ¬ F u u)
    (se : ∀ u v, E u v → E v u) (sf : ∀ u v, F u v → F v u) :
    Function.Injective (label f g) ∧
      ∃ S : Set (K × K × K), 0 ∉ S ∧ (∀ t ∈ S, -t ∈ S) ∧
        ∀ x y, adj E F x y ↔ label f g x - label f g y ∈ S := by
  have hi := injective hf hg
  refine ⟨hi, {t | ∃ x y, adj E F x y ∧ label f g x - label f g y = t}, ?_, ?_, ?_⟩
  · rintro ⟨x, y, h, h0⟩
    obtain rfl := hi (sub_eq_zero.mp h0)
    exact h.elim (fun H => he _ H.2) (fun H => hh _ H.2)
  · rintro t ⟨x, y, h, rfl⟩
    refine ⟨y, x, ?_, (neg_sub _ _).symm⟩
    exact h.elim (fun H => Or.inl ⟨H.1.symm, se _ _ H.2⟩)
      (fun H => Or.inr ⟨H.1.symm, sf _ _ H.2⟩)
  · intro x y
    refine ⟨fun h => ⟨x, y, h, rfl⟩, ?_⟩
    rintro ⟨a, b, h, hc⟩
    exact transfer ht hf hg he hh h hc

end CartesianCayley

#print axioms CartesianCayley.decode
#print axioms CartesianCayley.label
#print axioms CartesianCayley.injective
#print axioms CartesianCayley.adj
#print axioms CartesianCayley.transfer
#print axioms CartesianCayley.induced
