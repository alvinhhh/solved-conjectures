import BurnBase
import Mathlib.Data.Set.Image

/-! Fibre filling for the tripled system: a closed set over `U` is a section or everything. -/
namespace TripleBurn

variable {X : Type} [DecidableEq X] {s : Op X}

private theorem third_label : ∀ i j k : F, i ≠ j → k = i ∨ k = j ∨ k = 0 - i - j := by decide

private theorem neg_double : ∀ i : F, 0 - i - i = i := by decide

private theorem lift_label : ∀ d m k : F, d - (d - m - k) - m = k := by decide

private theorem label_sum : ∀ a b : F, a + b + (1 - a - b) = 1 := by decide

private theorem triple_apply (s : Op X) (c : F) (x y : X) (i j : F) :
    triple s c (x, i) (y, j) = (s x y, (if x = y then 0 else c) - i - j) := rfl

omit [DecidableEq X] in
private theorem eq_mul_iff (hs : Steiner s) (x y : X) : x = s x y ↔ x = y := by
  constructor
  · intro h
    have h1 := hs.cancel x y
    rw [← h, hs.idem] at h1
    exact h1
  · intro h
    rw [← h, hs.idem]

theorem triple_steiner (hs : Steiner s) (c : F) : Steiner (triple s c) where
  idem := by
    rintro ⟨x, i⟩
    rw [triple_apply, hs.idem, ite_eq_left rfl, neg_double]
  comm := by
    rintro ⟨x, i⟩ ⟨y, j⟩
    rw [triple_apply, triple_apply, hs.comm x y]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h.symm, sub_right_comm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm), sub_right_comm]
  cancel := by
    rintro ⟨x, i⟩ ⟨y, j⟩
    rw [triple_apply, triple_apply, hs.cancel]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left ((eq_mul_iff hs x y).2 h), sub_sub_cancel]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ((eq_mul_iff hs x y).1 e)), sub_sub_cancel]

theorem fill_fibres (hs : Steiner s) {c : F} {U : Set X} (hu : Closed s U) {K : Set (X × F)}
    (hk : Closed (triple s c) K) (he : U ⊆ Prod.fst '' K) {x : X} (hx : x ∈ U) {i j : F}
    (hi : (x, i) ∈ K) (hj : (x, j) ∈ K) (hij : i ≠ j) : above U ⊆ K := by
  have hall : ∀ k : F, (x, k) ∈ K := by
    intro k
    have h3 := hk _ hi _ hj
    rw [triple_apply, hs.idem, ite_eq_left rfl] at h3
    rcases third_label i j k hij with h | h | h
    · rw [h]; exact hi
    · rw [h]; exact hj
    · rw [h]; exact h3
  rintro ⟨y, k⟩ hy
  have hy' : y ∈ U := hy
  have hz : s x y ∈ U := hu x hx y hy'
  obtain ⟨⟨z, m⟩, hzm, hzeq⟩ := he hz
  have hzeq' : z = s x y := hzeq
  rw [hzeq'] at hzm
  have h1 := hk _ (hall ((if x = s x y then 0 else c) - m - k)) _ hzm
  rw [triple_apply, hs.cancel, lift_label] at h1
  exact h1

theorem section_or_full (hs : Steiner s) {U : Set X} (hu : Closed s U) {K : Set (X × F)}
    (hk : Closed (triple s 1) K) (he : U ⊆ Prod.fst '' K) :
    (∃ f : X → F, SectionSum s U f) ∨ above U ⊆ K := by
  by_cases hd : ∃ x ∈ U, ∃ i j : F, (x, i) ∈ K ∧ (x, j) ∈ K ∧ i ≠ j
  · obtain ⟨x, hx, i, j, hi, hj, hij⟩ := hd
    exact Or.inr (fill_fibres hs hu hk he hx hi hj hij)
  · left
    have huniq : ∀ x ∈ U, ∀ i j : F, (x, i) ∈ K → (x, j) ∈ K → i = j := by
      intro x hx i j hi hj
      by_contra hij
      exact hd ⟨x, hx, i, j, hi, hj, hij⟩
    have hex : ∀ x ∈ U, ∃ i : F, (x, i) ∈ K := by
      intro x hx
      obtain ⟨⟨z, m⟩, hzm, hzeq⟩ := he hx
      have hzeq' : z = x := hzeq
      rw [hzeq'] at hzm
      exact ⟨m, hzm⟩
    obtain ⟨f, hf⟩ : ∃ f : X → F, ∀ z ∈ U, (z, f z) ∈ K := by
      classical
      refine ⟨fun z => if h : ∃ i : F, (z, i) ∈ K then Classical.choose h else 0, ?_⟩
      intro z hz
      have h := hex z hz
      show (z, (if h : ∃ i : F, (z, i) ∈ K then Classical.choose h else 0)) ∈ K
      rw [dite_eq_left h]
      exact Classical.choose_spec h
    refine ⟨f, ?_⟩
    intro x hx y hy hxy
    have hxy' : s x y ∈ U := hu x hx y hy
    have h1 := hk _ (hf x hx) _ (hf y hy)
    rw [triple_apply, ite_eq_right hxy] at h1
    have h2 : f (s x y) = 1 - f x - f y := huniq _ hxy' _ _ (hf _ hxy') h1
    rw [h2]
    exact label_sum (f x) (f y)

end TripleBurn

#print axioms TripleBurn.triple_steiner
#print axioms TripleBurn.fill_fibres
#print axioms TripleBurn.section_or_full
