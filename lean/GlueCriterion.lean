import GlueStability
import GlueDensity
import GlueFree
import GlueStrip

/-! From length density to a wedge, up to two strips of bounded width. -/
namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y a b c d D E : ℕ}

/-- The two designations are used only when the positive maximum gap exists. -/
def Bland (A : AddSubmonoid ℕ) : Prop :=
  ∃ D : ℕ, Sharp A D ∧ 0 < D ∧ lengthDensity A = 1 / (D : ℝ)

def Tasty (A : AddSubmonoid ℕ) : Prop :=
  ∃ D : ℕ, Sharp A D ∧ 0 < D ∧ 1 / (D : ℝ) < lengthDensity A

theorem Sharp.min_bound (h : Sharp A D) (h' : Bounds A E) : D ≤ E := by
  rcases h.2 with hz | ⟨n, hn⟩
  · omega
  · exact h' n D hn

theorem Sharp.unique (h : Sharp A D) (h' : Sharp A E) : D = E :=
  Nat.le_antisymm (h.min_bound h'.1) (h'.min_bound h.1)

theorem Sharp.bland (h : Sharp A D) (hA : Cof A) (hd : 0 < D) :
    Bland A ↔ Witness A D := by
  rw [← lengthDensity_eq_iff_witness hA h hd]
  constructor
  · rintro ⟨E, he, _, hE⟩
    rwa [h.unique he]
  · exact fun he => ⟨D, h, hd, he⟩

theorem Valid.bland (h : Valid A B x y) (hA : Cof A) (hB : Cof B) :
    Bland (glue A B x y) ↔ ByGaps (glue A B x y) := by
  have hc := h.cof hA hB
  obtain ⟨D, hs⟩ := hc.sharp
  have hp := h.sharp_pos hs
  rw [hs.bland hc hp, ← lengthDensity_eq_iff_witness hc hs hp,
    lengthDensity_eq_iff_byGaps hc hs hp]

theorem Valid.tasty (h : Valid A B x y) (hA : Cof A) (hB : Cof B) :
    Tasty (glue A B x y) ↔ ¬ Bland (glue A B x y) := by
  constructor
  · rintro ⟨d, hd, _, hlt⟩ ⟨e, he, _, heq⟩
    rw [hd.unique he, heq] at hlt
    exact (lt_irrefl _ hlt)
  · intro hn
    obtain ⟨d, hd⟩ := (h.cof hA hB).sharp
    have hp := h.sharp_pos hd
    refine ⟨d, hd, hp, ?_⟩
    exact lt_of_le_of_ne (lengthDensity_lower hd hp) (fun e => hn ⟨d, hd, hp, e.symm⟩)

/-- At least one of the factors attaining the larger gap is bland. -/
def Condition (A B : AddSubmonoid ℕ) (D E : ℕ) : Prop :=
  (E ≤ D ∧ Bland A) ∨ (D ≤ E ∧ Bland B)

private theorem dominant (hA : Cof A) (h : Sharp A D)
    (hp : 0 < max D E) :
    Witness A (max D E) ↔ E ≤ D ∧ Bland A := by
  constructor
  · intro hw
    have he := hw.le_bound h.1
    have hle : E ≤ D := by omega
    rw [max_eq_left hle] at hw
    exact ⟨hle, (h.bland hA (by omega)).mpr hw⟩
  · rintro ⟨hle, hb⟩
    rw [max_eq_left hle]
    exact (h.bland hA (by omega)).mp hb

theorem large_classification (hA : Cof A) (hB : Cof B)
    (ha : Sharp A D) (hb : Sharp B E) (hp : 0 < max D E) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K, Valid A B x y →
      (Bland (glue A B x y) ↔
        Condition A B D E ∧ BoundedGaps (L A x ∪ L B y) (max D E)) := by
  have hg : (∃ n, Gap (L A n) (max D E)) ∨ (∃ n, Gap (L B n) (max D E)) := by
    rcases Nat.le_total D E with h | h
    · right
      rw [max_eq_right h]
      exact hb.2.resolve_left (by omega)
    · left
      rw [max_eq_left h]
      exact ha.2.resolve_left (by omega)
  obtain ⟨K, hK⟩ := quadrant hA hB (ha.1.mono (le_max_left ..)) (hb.1.mono (le_max_right ..)) hg
  refine ⟨K, ?_⟩
  intro x hx y hy h
  have h' := dominant (E := D) hB hb (by omega)
  rw [max_comm E D] at h'
  rw [h.bland hA hB, hK x hx y hy h, dominant hA ha hp, h']
  rfl

theorem large_valid (hA : Cof A) (hB : Cof B)
    (ea : Extremes A a b) (eb : Extremes B c d) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K, Nat.Coprime x y → Valid A B x y := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  refine ⟨s+t+b+d+1, ?_⟩
  intro x hx y hy hxy
  refine ⟨by omega, by omega, hs _ (by omega), ht _ (by omega), ?_, ?_, hxy⟩
  · intro he
    have := (ea.2.2 x he).2
    omega
  · intro he
    have := (eb.2.2 y he).2
    omega

/-- Integer form of the limiting region, including the two free factors. -/
def Region (A B : AddSubmonoid ℕ) (D E a b c d x y : ℕ) : Prop :=
  max D E = 0 ∨ (Condition A B D E ∧ c*x ≤ b*y ∧ a*y ≤ d*x)

/-- For all admissible pairs away from fixed strips the classification is exact. -/
theorem large_region (hA : Cof A) (hB : Cof B) (ea : Extremes A a b)
    (eb : Extremes B c d) (ha : Sharp A D) (hb : Sharp B E) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K, (c*x + K ≤ b*y ∨ b*y + K < c*x) →
      (a*y + K ≤ d*x ∨ d*x + K < a*y) → Nat.Coprime x y →
      (Valid A B x y ∧ Bland (glue A B x y) ↔ Region A B D E a b c d x y) := by
  obtain ⟨s, hs⟩ := large_valid hA hB ea eb
  by_cases hz : max D E = 0
  · have he := (ha.zero_iff_top hA).mp (by omega)
    have hf := (hb.zero_iff_top hB).mp (by omega)
    subst A B
    refine ⟨s, ?_⟩
    intro x hx y hy _ _ hxy
    have h := hs x hx y hy hxy
    exact ⟨fun _ => Or.inl hz, fun _ => ⟨h, (h.bland hA hB).mpr h.free_byGaps⟩⟩
  obtain ⟨u, hu⟩ := large_classification hA hB ha hb (by omega)
  obtain ⟨v, hv⟩ := strip hA hB ea eb (ha.1.mono (le_max_left D E)) (hb.1.mono (le_max_right D E))
  refine ⟨s+u+v, ?_⟩
  intro x hx y hy hl hr hxy
  have h := hs x (by omega) y (by omega) hxy
  obtain ⟨hinner, houter⟩ := hv x (by omega) y (by omega)
  rw [and_iff_right h, hu x (by omega) y (by omega) h]
  unfold Region
  rw [or_iff_right hz]
  apply and_congr_right
  intro _
  constructor
  · intro hc
    have := houter hc
    omega
  · rintro ⟨_, _⟩
    exact hinner (by omega) (by omega)

#print axioms Gluing.Valid.tasty
#print axioms Gluing.large_classification
#print axioms Gluing.large_region
end Gluing
