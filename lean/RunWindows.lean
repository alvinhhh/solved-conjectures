import RunSpacing
import Mathlib.Data.Finset.Max

/-! Count the possible starting positions for each rank of a square root. -/
namespace RunLength
open Finset

def rootMin : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | j+2 => rootMin j + rootMin (j+1)

def windowsBound (n : ℕ) : ℕ := ∑ j ∈ range n, (n+1-2*rootMin j)

theorem rootMin_ge (j : ℕ) : j+2 ≤ rootMin j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j h k => rw [rootMin]; omega

theorem rootMin_mono : Monotone rootMin := by
  apply monotone_nat_of_le_succ
  rintro (_ | j)
  · decide
  · rw [show rootMin (j+2) = rootMin j + rootMin (j+1) from rfl]
    exact Nat.le_add_left _ _

private def shorter (T : Finset (ℕ × ℕ)) (i p : ℕ) :=
  T.filter fun x => x.1 = i ∧ x.2 < p

private def rootRank (T : Finset (ℕ × ℕ)) (x : ℕ × ℕ) :=
  (shorter T x.1 x.2).card

variable {T : Finset (ℕ × ℕ)} {i a b : ℕ}

private theorem rank_lt (ha : (i,a) ∈ T) (hab : a < b) :
    rootRank T (i,a) < rootRank T (i,b) := by
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hx, hi, h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hi, lt_trans h hab⟩
  · intro h
    have hx : (i,a) ∈ shorter T i b := mem_filter.mpr ⟨ha, rfl, hab⟩
    exact lt_irrefl a (mem_filter.mp (h hx)).2.2

/-- Removing the longest shorter root gives the preceding rank. -/
private theorem prev_rank {j : ℕ} (h : rootRank T (i,b) = j+1) :
    ∃ a < b, (i,a) ∈ T ∧ rootRank T (i,a) = j := by
  change (shorter T i b).card = j+1 at h
  obtain ⟨⟨k,a⟩, ha, hmax⟩ := exists_max_image (shorter T i b) Prod.snd
    (card_pos.mp (by omega))
  obtain ⟨ht, rfl, hab⟩ : (k,a) ∈ T ∧ k = i ∧ a < b := mem_filter.mp ha
  refine ⟨a, hab, ht, ?_⟩
  have he : shorter T k a = (shorter T k b).erase (k,a) := by
    ext ⟨u,v⟩
    constructor
    · intro hx
      obtain ⟨hx, hu, hv⟩ : (u,v) ∈ T ∧ u = k ∧ v < a := mem_filter.mp hx
      exact mem_erase.mpr ⟨by simp [hv.ne], mem_filter.mpr ⟨hx, hu, hv.trans hab⟩⟩
    · intro hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hx
      have hv : v ≤ a := hmax _ hm
      obtain ⟨ht', hu, _⟩ : (u,v) ∈ T ∧ u = k ∧ v < b := mem_filter.mp hm
      exact mem_filter.mpr ⟨ht', hu, lt_of_le_of_ne hv (fun e => hne (Prod.ext hu e))⟩
  change (shorter T k a).card = j
  rw [he, card_erase_of_mem ha, h, Nat.add_sub_cancel]

private theorem root_bound {α : Type*} {w : ℕ → α}
    (hs : ∀ x ∈ T, Square w x.1 x.2) {j : ℕ}
    (hb : (i,b) ∈ T) (h : rootRank T (i,b) = j) : rootMin j ≤ b := by
  induction j using Nat.twoStepInduction generalizing b with
  | zero => exact (hs _ hb).two
  | one =>
    obtain ⟨a, hab, ha, _⟩ := prev_rank h
    exact square_pair (hs _ ha) (hs _ hb) hab
  | more j ih ih' =>
    obtain ⟨a, hab, ha, ra⟩ := prev_rank h
    obtain ⟨p, hpa, hp, rp⟩ := prev_rank ra
    rw [rootMin]
    exact (Nat.add_le_add (ih hp rp) (ih' ha ra)).trans
      (three_squares (hs _ hp) (hs _ ha) (hs _ hb) hpa hab)

theorem windows_bound {α : Type*} {w : ℕ → α} {n : ℕ} (T : Finset (ℕ × ℕ))
    (ht : ∀ x ∈ T, Square w x.1 x.2 ∧ x.1 + 2*x.2 ≤ n) :
    T.card ≤ windowsBound n := by
  have room : ∀ x ∈ T, x.1 + 2 * rootMin (rootRank T x) ≤ n := by
    rintro ⟨i,b⟩ hb
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (root_bound (fun x hx => (ht x hx).1) hb rfl)) i) (ht _ hb).2
  have hr : Set.MapsTo (rootRank T) T (range n) := by
    intro x hx
    have := room x hx
    have := rootMin_ge (rootRank T x)
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hr, windowsBound]
  apply sum_le_sum
  intro j _
  refine le_trans ?_ (card_range (n+1-2*rootMin j)).le
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hT, hj⟩ := mem_filter.mp hx
    have h := room x hT
    rw [hj] at h
    exact mem_range.mpr (by omega)
  · rintro ⟨i,a⟩ hx ⟨k,b⟩ hy (hik : i = k)
    subst k
    obtain ⟨ha, ra⟩ := mem_filter.mp hx
    obtain ⟨hb, rb⟩ := mem_filter.mp hy
    rcases lt_trichotomy a b with h | rfl | h
    · exact False.elim ((rank_lt ha h).ne (ra.trans rb.symm))
    · rfl
    · exact False.elim ((rank_lt hb h).ne (rb.trans ra.symm))

end RunLength
