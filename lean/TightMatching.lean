import TightSides
import Mathlib.Basic.Finite.Set

/-! Coordinates on the two sides of the matching test. -/

namespace TightCayley.Pattern.Sides

variable {V D : Type} {P : Pattern V D} (B : P.Sides) (a : B.I)

open scoped Classical

noncomputable def index (x : V) : B.L :=
  if hx : B.left x then ⟨x,hx⟩ else (B.matching a).symm ⟨x,hx⟩

theorem index_left (x : B.L) : B.index a x.1 = x := by
  rw [index, dite_eq_left x.2]

theorem index_right (y : B.R) : B.index a y.1 = (B.matching a).symm y := by
  rw [index, dite_eq_right y.2]

theorem coord (i : B.I) (x : B.L) :
    B.index a (B.matching i x).1 = B.norm a i x :=
  B.index_right a _

theorem positive_arc (i : B.I) (x y : V) : P.arc x i.1 y ↔
    B.left x ∧ ¬B.left y ∧ B.index a y = B.norm a i (B.index a x) := by
  constructor
  · intro he
    have hx := (B.left_of_arc he).mpr i.2
    have hy : ¬B.left y := fun g => (B.right_of_arc he).mp g i.2
    refine ⟨hx,hy,?_⟩
    let z : B.L := ⟨x,hx⟩
    have hz := P.out he (B.matching_arc i z)
    rw [hz, B.coord]
    exact congrArg _ (B.index_left a z).symm
  · rintro ⟨hx,hy,h⟩
    let u : B.L := ⟨x,hx⟩
    let v : B.R := ⟨y,hy⟩
    have hu : B.index a x = u := B.index_left a u
    have hv : B.index a y = (B.matching a).symm v := B.index_right a v
    rw [hu, hv] at h
    have eq : v = B.matching i u := (B.matching a).symm.injective h
    have hval : y = (B.matching i u).1 := congrArg Subtype.val eq
    rw [hval]
    exact B.matching_arc i u

theorem index_injective {x y : V} (he : B.index a x = B.index a y)
    (hc : B.left x ↔ B.left y) : x = y := by
  by_cases hx : B.left x
  · rw [index, index, dite_eq_left hx, dite_eq_left (hc.mp hx)] at he
    exact congrArg Subtype.val he
  · have hy : ¬B.left y := mt hc.mpr hx
    rw [index, index, dite_eq_right hx, dite_eq_right hy] at he
    exact congrArg Subtype.val ((B.matching a).symm.injective he)

theorem spans [Finite V] (hc : P.Connected) (r : B.L) :
    Spans (fun i => ⇑(B.norm a i)) r := by
  intro C h0 hs
  have back (i : B.I) (x : B.L) (hy : C (B.norm a i x)) : C x := by
    let f (z : {t : B.L // C t}) : {t : B.L // C t} := ⟨B.norm a i z.1,hs i _ z.2⟩
    have hi : Function.Injective f := by
      intro z w he
      exact Subtype.ext ((B.norm a i).injective (congrArg Subtype.val he))
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨B.norm a i x,hy⟩
    have hx : z.1 = x := (B.norm a i).injective (congrArg Subtype.val hz)
    exact hx ▸ z.2
  have all : ∀ x : V, C (B.index a x) := by
    refine hc r.1 (fun x => C (B.index a x)) ?_ ?_
    · simpa only [B.index_left] using h0
    · intro x s y hx h
      by_cases hp : B.pos s
      · let i : B.I := ⟨s,hp⟩
        have hh := ((B.positive_arc a i x y).mp h).2.2
        exact hh.symm ▸ hs i _ hx
      · let i : B.I := ⟨P.rev s, (B.opp s).mpr hp⟩
        have hh := ((B.positive_arc a i y x).mp (P.reverse h)).2.2
        apply back i
        rw [← hh]
        exact hx
  intro x
  simpa only [B.index_left] using all x.1

theorem group [Finite V] (hc : P.Connected) (ha : B.Commutes a) (r : B.L) :
    ∃ _inst : AddCommGroup B.L, (0 : B.L) = r ∧
      ∀ i x, B.norm a i x = x + B.norm a i r :=
  group_from_moves (fun i => ⇑(B.norm a i)) r (B.spans a hc r) ha
    (fun i => (B.norm a i).surjective)

end TightCayley.Pattern.Sides
