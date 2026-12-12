import RankExtract
import RankHamming
import RankLinearity
import RankRadical
import RankSlots

/-!
# A kernel obstruction to decreasing the affine rank

An equivalence can lower full rank only if the check it creates avoids all
coordinates moved by translation symmetries of the original conic code.
-/

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*} [Field F] {C : Set (J → F)}

private theorem check_agree {s : Finset J} {f : J → Equiv.Perm F}
    {x y : J → F} (h : ∀ i ∈ s, x i = y i) : check s f x = check s f y :=
  Finset.sum_congr rfl fun i hi => congrArg (f i) (h i hi)

/-- On a scalar-closed code, requiring all multiples of the shift is automatic. -/
theorem shift_iff (hc : Conic C) (h : J → F) :
    Shift C h ↔ ∀ c ∈ C, c + h ∈ C := by
  constructor
  · intro hh c hcm
    simpa using hh c hcm 1
  · intro hh c hcm a
    by_cases ha : a = 0
    · simpa [ha]
    have e := hc _ (hh _ (hc c hcm a⁻¹)) a
    simpa [smul_add, smul_smul, ha] using e

variable [Fintype F]

theorem avoids_shifts (hp : Perfect C) (hc : Conic C) (hr : affineSpan F C = ⊤)
    {s : Finset J} {f : J → Equiv.Perm F} (hs : 3 ≤ s.card)
    (hf : ∀ j, f j 0 = 0) (hv : ∀ x ∈ C, check s f x = 0)
    (i : J) (hi : i ∈ s) (h : J → F) (hh : Shift C h) : h i = 0 := by
  by_contra hhi
  have hsc : ∀ w : J → F, check s f w = 0 → ∀ a : F, check s f (a • w) = 0 := by
    intro w hw a
    obtain ⟨c, hcm, hcw⟩ := check_lift hp hv w hw
    exact (check_agree (x := a • w) (y := a • c) (s := s) (f := f) fun j hj => by
      simp [hcw j hj]).trans (hv _ (hc c hcm a))
  have htr : ∀ w : J → F, check s f w = 0 → ∀ a : F, check s f (w + a • h) = 0 := by
    intro w hw a
    obtain ⟨c, hcm, hcw⟩ := check_lift hp hv w hw
    exact (check_agree (x := w + a • h) (y := c + a • h) (s := s) (f := f) fun j hj => by
      simp [hcw j hj]).trans (hv _ (hh c hcm a))
  have ha := additive_symbol (f i) (hf i) (scale_eq hs hi hf hsc)
    (translate_eq hs hi hf h hhi htr)
  exact linear_obstruction hi hf hsc ha hv hr

variable [Fintype J]

/-- Coordinates fixed by every translation preserving the code. -/
def fixedPositions (C : Set (J → F)) : Finset J :=
  Finset.univ.filter fun i => ∀ h : J → F, (∀ c ∈ C, c + h ∈ C) → h i = 0

/-- A drop in rank forces an entire check support into the fixed positions. -/
theorem drop_bound (hp : Perfect C) (hc : Conic C) (hr : affineSpan F C = ⊤)
    {H : ℕ} (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (h3 : 3 ≤ H) (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (hdrop : affineSpan F (relabel σ π '' C) ≠ ⊤) :
    H ≤ (fixedPositions C).card := by
  obtain ⟨c, ⟨hc', _⟩, _⟩ := hp 0
  have h0 : 0 ∈ C := by simpa using hc c hc' 0
  obtain ⟨s, f, hn, hf, hv⟩ := extract h0 σ π hdrop
  have he : H = s.card :=
    Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hH.trans (support_count hp hn hv).symm)
  rw [he] at h3 ⊢
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h hh =>
    avoids_shifts hp hc hr h3 hf hv i hi h ((shift_iff hc h).mpr hh)⟩

theorem kernel_rigidity (hp : Perfect C) (hc : Conic C) (hr : affineSpan F C = ⊤)
    {H : ℕ} (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (h3 : 3 ≤ H) (hk : (fixedPositions C).card < H)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' C) = ⊤ :=
  by_contra fun h => (Nat.not_le_of_lt hk) (drop_bound hp hc hr hH h3 σ π h)

end RankKernel
