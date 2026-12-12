import DisjointFibers

/-! Lift one factor by full preimage and all remaining factors by a section. -/
namespace DisjointFactors
open Finset
universe u
variable {G Q : Type u} [Group G] [Group Q] {f : G →* Q} {s : Q → G}

private theorem section_factor (hs : Function.RightInverse s f) (S : Finset Q) :
    ∃ C : Finset G, C.card = S.card ∧ ∀ a ∈ S, s a ∈ C := by
  classical
  have hi : Function.Injective s := by
    intro a b hab
    exact (hs a).symm.trans ((congrArg f hab).trans (hs b))
  exact ⟨S.image s, card_image_of_injective S hi, fun _ ha => mem_image_of_mem s ha⟩

private theorem section_list (hs : Function.RightInverse s f) (L : List (Finset Q)) :
    ∃ T : List (Finset G), sizes T = sizes L ∧
      ∀ y, Represents L y → ∃ x, Represents T x ∧ f x = y := by
  induction L with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro y hy
    exact ⟨1, (represents_nil _).mpr rfl, (map_one f).trans ((represents_nil y).mp hy).symm⟩
  | cons S L ih =>
    obtain ⟨C, hc, hm⟩ := section_factor hs S
    obtain ⟨T, ht, hr⟩ := ih
    refine ⟨C::T, ?_, ?_⟩
    · change C.card :: sizes T = S.card :: sizes L
      rw [hc, ht]
    · intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := (represents_cons S L y).mp hy
      obtain ⟨x, hx, he⟩ := hr b hb
      refine ⟨s a * x, (represents_cons C T _).mpr ⟨s a, hm a ha, x, hx, rfl⟩, ?_⟩
      rw [map_mul, hs a, he]

theorem lift {p : ℕ} (hf : Fibers f p) (hs : Function.RightInverse s f)
    {L : List (Finset Q)} {l r : List ℕ} {u : ℕ} (hL : sizes L = l ++ u::r) :
    ∃ T : List (Finset G), sizes T = l ++ (p*u)::r ∧
      ∀ x : G, Represents L (f x) → Represents T x := by
  induction l generalizing L with
  | nil =>
    cases L with
    | nil => simp [sizes] at hL
    | cons S L =>
      change S.card :: sizes L = u :: r at hL
      obtain ⟨hS, htail⟩ := List.cons.inj hL
      obtain ⟨C, hc, hm⟩ := lift_set hf S
      obtain ⟨T, ht, hr⟩ := section_list hs L
      refine ⟨C::T, ?_, ?_⟩
      · change C.card :: sizes T = p*u :: r
        rw [hc, hS, ht, htail]
      · intro x hx
        obtain ⟨a, ha, b, hb, hab⟩ := (represents_cons S L _).mp hx
        obtain ⟨y, hy, he⟩ := hr b hb
        refine (represents_cons C T x).mpr ⟨x*y⁻¹, (hm _).mpr ?_, y, hy, ?_⟩
        · rw [map_mul, map_inv, he, ← hab, mul_assoc, mul_inv_cancel, mul_one]
          exact ha
        · rw [mul_assoc, inv_mul_cancel, mul_one]
  | cons v l ih =>
    cases L with
    | nil => simp [sizes] at hL
    | cons S L =>
      change S.card :: sizes L = v :: (l ++ u::r) at hL
      obtain ⟨hS, htail⟩ := List.cons.inj hL
      obtain ⟨C, hc, hm⟩ := section_factor hs S
      obtain ⟨T, ht, hr⟩ := ih htail
      refine ⟨C::T, ?_, ?_⟩
      · change C.card :: sizes T = v :: (l ++ (p*u)::r)
        rw [hc, hS, ht]
      · intro x hx
        obtain ⟨a, ha, b, hb, hab⟩ := (represents_cons S L _).mp hx
        refine (represents_cons C T x).mpr ⟨s a, hm a ha, (s a)⁻¹*x, hr _ ?_, ?_⟩
        · rw [map_mul, map_inv, hs a, ← hab, ← mul_assoc, inv_mul_cancel, one_mul]
          exact hb
        · rw [← mul_assoc, mul_inv_cancel, one_mul]

end DisjointFactors
