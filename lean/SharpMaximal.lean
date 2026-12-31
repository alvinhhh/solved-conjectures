import SharpAntichain
import SharpDivisor

/-! Every valid series sits inside a maximal family with divisible count.
The reduced series parametrize the maximal families without repetitions. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] [Finite G] {A : Set G} {s r : Series G}

def MaxFamily (A : Set G) (s : Series G) : Prop :=
  ∀ r, Allowed A r → family A s ⊆ family A r → family A r ⊆ family A s

theorem maximal_iff (z : Spans A) (v : Allowed A s) : MaxFamily A s ↔ Reduced A s := by
  constructor
  · intro h
    rcases extend_series (spacing_two G) z v with ok | ⟨u,hu,inc,g⟩
    · exact ok
    · have eq := Set.Subset.antisymm inc (h u hu inc)
      have e := congrArg (fun X : Set (Set G) => Nat.card X) eq
      rw [family_card z.nonempty v,family_card z.nonempty hu] at e
      have pos : 0 < bound A s := Nat.mul_pos (factor_pos _ _ _) (weight_pos _ _)
      have hi := g.le
      omega
  · intro tr u hu inc
    obtain ⟨r,hr,rr,sub,_⟩ := reduced_multiple z hu
    have e := Reduced.eq_of_subset z.nonempty v hr tr rr (Set.Subset.trans inc sub)
    rw [e]
    exact sub

theorem MaxFamily.only (z : Spans A) (v : Allowed A s) (h : MaxFamily A s)
    (u : Allowed A r) (sub : family A s ⊆ family A r) : s = r := by
  have hr : MaxFamily A r := fun w hw inc =>
    Set.Subset.trans (h w hw (Set.Subset.trans sub inc)) sub
  exact Reduced.eq_of_subset z.nonempty v u ((maximal_iff z v).mp h)
    ((maximal_iff z u).mp hr) sub

theorem maximal_multiple (z : Spans A) (v : Allowed A s) :
    ∃ r, Allowed A r ∧ MaxFamily A r ∧ family A s ⊆ family A r ∧ bound A s ∣ bound A r := by
  obtain ⟨r,hr,tr,inc,dvd⟩ := reduced_multiple z v
  exact ⟨r,hr,(maximal_iff z hr).mpr tr,inc,dvd⟩

theorem exact_family (ha : A.Nonempty) (v : Allowed A s) :
    bound A s = count ⊥ A ↔ family A s = codes ⊥ A := by
  rw [← family_card ha v,count]
  refine ⟨?_,fun e => by rw [e]⟩
  intro h
  let f : family A s → codes ⊥ A := fun B => ⟨B.val,B.property.1⟩
  have inj : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun b : codes ⊥ A => b.val) he)
  have sur := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,h⟩).surjective
  apply Set.Subset.antisymm (fun _ hb => hb.1)
  intro D hD
  obtain ⟨B,e⟩ := sur ⟨D,hD⟩
  have a : B.val = D := congrArg (fun b : codes ⊥ A => b.val) e
  exact a ▸ B.property

theorem sharp_ascent {m : ℕ} (sp : Spacing G m) (hm : 2 ≤ m) (hz : (0 : G) ∈ A)
    (v : Allowed A s) (e : bound A s = count ⊥ A) (u : Allowed A r) :
    Ascent A m r s := by
  have z := sharp_spans v hz e
  obtain ⟨w,hw,tr,p⟩ := ascend sp hm z u
  have sub : family A w ⊆ family A s := by
    rw [(exact_family z.nonempty v).mp e]
    exact fun _ h => h.1
  have eq := MaxFamily.only z hw ((maximal_iff z hw).mpr tr) v sub
  exact eq ▸ p

theorem sharp_divides (hz : (0 : G) ∈ A)
    (v : Allowed A s) (e : bound A s = count ⊥ A) (u : Allowed A r) :
    bound A r ∣ count ⊥ A := by
  rw [← e]
  exact (sharp_ascent (spacing_two G) le_rfl hz v e u).dvd


end SharpSeries
