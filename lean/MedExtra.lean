import MedGreatest
import Lean.Elab.Tactic.Omega

noncomputable section

namespace Med.Extra

def triangle : Set E := {(0, 0), (8, 2), (2, 4)}

def B : Set E := {(0, 0), (8, 2), (2, 4), (4, 2)}

theorem generators_even : ∀ q ∈ B, EvenPt q := by
  intro q hq
  simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨4, 1, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨2, 1, by norm_num⟩

theorem triangle_nondegenerate : area (0, 0) (8, 2) (2, 4) ≠ 0 := by
  norm_num [area, D]

theorem extra_in_triangle : ((4, 2) : E) ∈ convexHull ℝ triangle := by
  have h := combo (convex_convexHull ℝ triangle)
    (subset_convexHull ℝ triangle (show ((0, 0) : E) ∈ triangle by simp [triangle]))
    (subset_convexHull ℝ triangle (show ((8, 2) : E) ∈ triangle by simp [triangle]))
    (subset_convexHull ℝ triangle (show ((2, 4) : E) ∈ triangle by simp [triangle]))
    (a := 2 / 7) (b := 3 / 7) (c := 2 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

theorem hull_eq_triangle : convexHull ℝ B = convexHull ℝ triangle := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ triangle)
    intro q hq
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ triangle (by simp [triangle])
    · exact subset_convexHull ℝ triangle (by simp [triangle])
    · exact subset_convexHull ℝ triangle (by simp [triangle])
    · exact extra_in_triangle
  · apply convexHull_mono
    intro q hq
    simp only [triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> simp [B]

lemma midpoint_mono {S T : Set E} (h : S ⊆ T) : Mid S ⊆ Mid T := by
  rintro x ⟨u, hu, v, hv, eu, ev, ne, eq⟩
  exact ⟨u, h hu, v, h hv, eu, ev, ne, eq⟩

lemma extend_mediated {S L : Set E} (h : Mediated S L) :
    Mediated S (L ∪ Mid L) := by
  refine ⟨fun _ hx => .inl (h.1 hx), ?_, ?_⟩
  · rintro x (hx | hx)
    · exact h.2.1 hx
    · have k := midpt hx
      exact ⟨k.1, convexHull_min (fun _ hy => (h.2.1 hy).2)
        (convex_convexHull ℝ S) k.2⟩
  · rintro x (hx | hx)
    · rcases h.2.2 hx with hx | hx
      · exact .inl hx
      · exact .inr (midpoint_mono Set.subset_union_left hx)
    · exact .inr (midpoint_mono Set.subset_union_left hx)

theorem six_two_midpoint : ((6, 2) : E) ∈ Mid B := by
  refine ⟨(4, 2), by simp [B], (8, 2), by simp [B],
    ⟨2, 1, by norm_num⟩, ⟨4, 1, by norm_num⟩, ?_, ?_⟩ <;> norm_num

theorem four_three_midpoint : ((4, 3) : E) ∈ Mid (B ∪ Mid B) := by
  refine ⟨(6, 2), .inr six_two_midpoint, (2, 4), .inl (by simp [B]),
    ⟨3, 1, by norm_num⟩, ⟨1, 2, by norm_num⟩, ?_, ?_⟩ <;> norm_num

theorem four_three_in_mms : ((4, 3) : E) ∈ MMS B := by
  have h : Mediated B B := ⟨Set.Subset.rfl, basic generators_even,
    Set.subset_union_left⟩
  exact ⟨(B ∪ Mid B) ∪ Mid (B ∪ Mid B), extend_mediated (extend_mediated h),
    .inr four_three_midpoint⟩

theorem four_three_not_first_layer : ((4, 3) : E) ∉ B ∪ Mid B := by
  rintro (h | ⟨u, hu, v, hv, _, _, _, he⟩)
  · norm_num [B] at h
  · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;> norm_num at he

/-- The three supporting half-spaces of the triangle. -/
def region : Set E := {p | p.1 ≤ 4 * p.2 ∧ p.2 ≤ 2 * p.1 ∧ p.1 + 3 * p.2 ≤ 14}

lemma region_convex : Convex ℝ region := by
  rintro p ⟨p₁, p₂, p₃⟩ q ⟨q₁, q₂, q₃⟩ a b ha hb hab
  change a * p.1 + b * q.1 ≤ 4 * (a * p.2 + b * q.2) ∧
    a * p.2 + b * q.2 ≤ 2 * (a * p.1 + b * q.1) ∧
    (a * p.1 + b * q.1) + 3 * (a * p.2 + b * q.2) ≤ 14
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left p₁ ha, mul_le_mul_of_nonneg_left q₁ hb]
  · nlinarith [mul_le_mul_of_nonneg_left p₂ ha, mul_le_mul_of_nonneg_left q₂ hb]
  · nlinarith [mul_le_mul_of_nonneg_left p₃ ha, mul_le_mul_of_nonneg_left q₃ hb]

theorem hull_halfspaces : convexHull ℝ B ⊆ region := by
  apply convexHull_min _ region_convex
  intro p hp
  simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [region]

theorem two_two_in_pts : ((2, 2) : E) ∈ pts B := by
  refine ⟨⟨2, 2, by norm_num⟩, ?_⟩
  have h := combo (convex_convexHull ℝ B)
    (subset_convexHull ℝ B (show ((0, 0) : E) ∈ B by simp [B]))
    (subset_convexHull ℝ B (show ((8, 2) : E) ∈ B by simp [B]))
    (subset_convexHull ℝ B (show ((2, 4) : E) ∈ B by simp [B]))
    (a := 3 / 7) (b := 1 / 7) (c := 3 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1; norm_num

theorem two_two_not_midpoint : ((2, 2) : E) ∉ Mid (pts B) := by
  rintro ⟨u, hu, v, hv, ⟨a, b, rfl⟩, ⟨c, d, rfl⟩, ne, he⟩
  obtain ⟨h₁, h₂, h₃⟩ := hull_halfspaces hu.2
  obtain ⟨k₁, k₂, k₃⟩ := hull_halfspaces hv.2
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add] at hx hy
  change 2 * (a : ℝ) ≤ 4 * (2 * (b : ℝ)) at h₁
  change 2 * (b : ℝ) ≤ 2 * (2 * (a : ℝ)) at h₂
  change 2 * (a : ℝ) + 3 * (2 * (b : ℝ)) ≤ 14 at h₃
  change 2 * (c : ℝ) ≤ 4 * (2 * (d : ℝ)) at k₁
  change 2 * (d : ℝ) ≤ 2 * (2 * (c : ℝ)) at k₂
  change 2 * (c : ℝ) + 3 * (2 * (d : ℝ)) ≤ 14 at k₃
  have ab₁ : a ≤ 4 * b := by exact_mod_cast (show (a : ℝ) ≤ 4 * b by linarith)
  have ab₂ : b ≤ 2 * a := by exact_mod_cast (show (b : ℝ) ≤ 2 * a by linarith)
  have ab₃ : a + 3 * b ≤ 7 := by exact_mod_cast (show (a : ℝ) + 3 * b ≤ 7 by linarith)
  have cd₁ : c ≤ 4 * d := by exact_mod_cast (show (c : ℝ) ≤ 4 * d by linarith)
  have cd₂ : d ≤ 2 * c := by exact_mod_cast (show (d : ℝ) ≤ 2 * c by linarith)
  have cd₃ : c + 3 * d ≤ 7 := by exact_mod_cast (show (c : ℝ) + 3 * d ≤ 7 by linarith)
  have ac : a + c = 2 := by exact_mod_cast (show (a : ℝ) + c = 2 by linarith)
  have bd : b + d = 2 := by exact_mod_cast (show (b : ℝ) + d = 2 by linarith)
  have eq₁ : a = c := by omega
  have eq₂ : b = d := by omega
  exact ne (by rw [eq₁, eq₂])

theorem two_two_not_mms : ((2, 2) : E) ∉ MMS B := by
  rintro ⟨L, hL, hx⟩
  rcases hL.2.2 hx with h | h
  · norm_num [B] at h
  · exact two_two_not_midpoint (midpoint_mono hL.2.1 h)

theorem first_strict : B ∪ Mid B ⊂ MMS B := by
  exact (Set.ssubset_iff_of_subset (low generators_even)).mpr
    ⟨(4, 3), four_three_in_mms, four_three_not_first_layer⟩

theorem second_strict : MMS B ⊂ pts B := by
  have h : MMS B ⊆ pts B := fun _ ⟨_, hL, hx⟩ => hL.2.1 hx
  exact (Set.ssubset_iff_of_subset h).mpr ⟨(2, 2), two_two_in_pts, two_two_not_mms⟩

/-- Adding the protected even generator (4,2) preserves the triangular hull
but makes both elementary mediated-set inclusions strict. -/
theorem four_generator_example :
    (∀ q ∈ B, EvenPt q) ∧
    convexHull ℝ B = convexHull ℝ triangle ∧
    area (0, 0) (8, 2) (2, 4) ≠ 0 ∧
    B ∪ Mid B ⊂ MMS B ∧ MMS B ⊂ pts B :=
  ⟨generators_even, hull_eq_triangle, triangle_nondegenerate, first_strict, second_strict⟩

/-- Both usual definitions have the same greatest set in the example. -/
theorem four_generator_greatest :
    IsGreatest {L | FiniteMediated B L} (MMS B) ∧
    IsGreatest {L | Mediated B L} (MMS B) ∧
    B ∪ Mid B ⊂ MMS B ∧ MMS B ⊂ pts B := by
  have f : B.Finite := by simp [B]
  have b : B.Nonempty := ⟨(0,0), by simp [B]⟩
  refine ⟨?_, greatest generators_even, first_strict, second_strict⟩
  rw [← finite_eq f b]
  exact finite_greatest generators_even f b

/-- Dropping both the hull and the finiteness conditions allows the entire
integer lattice, independently of the choice of even generators. -/
theorem unrestricted_lattice (S : Set E) (he : ∀ q ∈ S, EvenPt q) :
    IsGreatest {L : Set E | S ⊆ L ∧ (∀ q ∈ L, Z q) ∧ L ⊆ S ∪ Mid L}
      {x : E | Z x} := by
  refine ⟨⟨fun _ h => (he _ h).int, fun _ h => h, ?_⟩, fun _ h => h.2.1⟩
  rintro x hx
  right
  by_cases hz : x = (0,0)
  · subst x
    refine ⟨(-2,0), ⟨-2, 0, by norm_num⟩, (2,0), ⟨2, 0, by norm_num⟩,
      ⟨-1, 0, by norm_num⟩, ⟨1, 0, by norm_num⟩, ?_, ?_⟩ <;> norm_num
  obtain ⟨a, b, rfl⟩ := hx
  have ev : EvenPt (2 * (a : ℝ), 2 * (b : ℝ)) := ⟨a, b, rfl⟩
  refine ⟨(0, 0), ⟨0, 0, by norm_num⟩, _, ev.int, ⟨0, 0, by norm_num⟩, ev, ?_, ?_⟩
  · intro h
    apply hz
    ext
    · linarith [show (0 : ℝ) = 2 * a from congrArg Prod.fst h]
    · linarith [show (0 : ℝ) = 2 * b from congrArg Prod.snd h]
  · ext <;> simp [two_mul]

end Med.Extra
