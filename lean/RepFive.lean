import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic

/-!
# Four minimum-sum representations on five types

The coordinates are X, Y, Z, P, R, in that order. A profile records how many
voters of each type are present. One weight per coordinate imposes type
preservation. Competitors may use any integer quota.
-/

namespace MinRep

private def five_vec {α : Type} (x y z p r : α) (k : Fin 5) : α :=
  match k with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => p
  | _ => r

private def five_fits (c : Fin 5 → ℕ) : Prop :=
  c 0 ≤ 3 ∧ c 1 ≤ 4 ∧ c 2 ≤ 6 ∧ c 3 ≤ 1 ∧ c 4 ≤ 1

private def five_add (c : Fin 5 → ℕ) (a : Fin 5) : Fin 5 → ℕ :=
  fun t => c t + if t = a then 1 else 0

private def five_wins (w : Fin 5 → ℤ) (q : ℤ) (c : Fin 5 → ℕ) : Prop :=
  q ≤ w 0 * c 0 + w 1 * c 1 + w 2 * c 2 + w 3 * c 3 + w 4 * c 4

private def five_represents (game : (Fin 5 → ℕ) → Prop) (w : Fin 5 → ℤ) (q : ℤ) : Prop :=
  ∀ c, five_fits c → (five_wins w q c ↔ game c)

private def five_total (w : Fin 5 → ℤ) : ℤ :=
  3 * w 0 + 4 * w 1 + 6 * w 2 + w 3 + w 4

private def five_family (i : Fin 4) : Fin 5 → ℤ :=
  five_vec 20 13 12 (28 + (i.val : ℤ)) (44 - (i.val : ℤ))

private def five_game := five_wins (five_family 0) 72

-- These are precisely the two ranges where moving weight between P and R
-- could change an outcome with exactly one of those voters present.
private theorem five_gaps :
    ∀ x : Fin 4, ∀ y : Fin 5, ∀ z : Fin 7,
      let s := 20 * (x.val : ℤ) + 13 * (y.val : ℤ) + 12 * (z.val : ℤ)
      (s ≤ 27 ∨ 31 ≤ s) ∧ (s ≤ 40 ∨ 44 ≤ s) := by
  decide

private theorem five_agree (i : Fin 4) : five_represents five_game (five_family i) 72 := by
  intro c hc
  obtain ⟨hx, hy, hz, hp, hr⟩ := hc
  have gap := five_gaps ⟨c 0, Nat.lt_succ_of_le hx⟩ ⟨c 1, Nat.lt_succ_of_le hy⟩
    ⟨c 2, Nat.lt_succ_of_le hz⟩
  dsimp only at gap
  dsimp [five_game, five_wins, five_family, five_vec]
  rcases show c 3 = 0 ∨ c 3 = 1 by omega with h | h <;>
    rcases show c 4 = 0 ∨ c 4 = 1 by omega with k | k <;>
    simp [h, k] <;> omega

-- Use backgrounds of scores 40 (R versus any other type), 48 (P versus
-- X, Y, Z), 56 (X versus Y, Z), and 59 (Y versus Z).
private def five_background (a b : Fin 5) : Fin 5 → ℕ :=
  if a = 4 ∨ b = 4 then five_vec 2 0 0 0 0
  else if a = 3 ∨ b = 3 then five_vec 0 0 4 0 0
  else if a = 0 ∨ b = 0 then five_vec 1 0 3 0 0
  else five_vec 1 3 0 0 0

private theorem five_separated :
    ∀ a b : Fin 5, a ≠ b →
      let c := five_background a b
      five_fits c ∧ five_fits (five_add c a) ∧ five_fits (five_add c b) ∧
      five_fits (five_add (five_add c a) b) ∧
      ¬ (five_game (five_add c a) ↔ five_game (five_add c b)) := by
  unfold five_fits five_game five_wins
  decide

private theorem five_injective : Function.Injective five_family := by
  intro i j h
  have hp := congrFun h 3
  change (28 : ℤ) + i.val = 28 + (j.val : ℤ) at hp
  apply Fin.ext
  omega

private theorem five_candidates :
    ∀ i : Fin 4, (∀ t, 0 < five_family i t) ∧ five_total (five_family i) = 256 := by
  decide

private theorem five_lower (w : Fin 5 → ℤ) (q : ℤ) (h : five_represents five_game w q) :
    20 ≤ w 0 ∧ 13 ≤ w 1 ∧ 12 ≤ w 2 ∧ 72 ≤ q ∧ q ≤ w 3 + w 4 ∧ 256 ≤ five_total w := by
  have hl := mt (h (five_vec 1 3 1 0 0) (by unfold five_fits; decide)).mp
    (by unfold five_game five_wins; decide)
  have hz := (h (five_vec 0 0 6 0 0) (by unfold five_fits; decide)).mpr
    (by unfold five_game five_wins; decide)
  have hy := (h (five_vec 1 4 0 0 0) (by unfold five_fits; decide)).mpr
    (by unfold five_game five_wins; decide)
  have hx := (h (five_vec 3 0 1 0 0) (by unfold five_fits; decide)).mpr
    (by unfold five_game five_wins; decide)
  have hpr := (h (five_vec 0 0 0 1 1) (by unfold five_fits; decide)).mpr
    (by unfold five_game five_wins; decide)
  simp [five_wins, five_vec] at hl hz hy hx hpr
  unfold five_total
  omega

-- At equality, the component bounds are tight. Adding P to scores 44 and
-- 40 gives a winner and a loser, respectively, so precisely four splits remain.
private theorem five_exhaustive (w : Fin 5 → ℤ) (q : ℤ)
    (h : five_represents five_game w q) (ht : five_total w = 256) :
    q = 72 ∧ ∃ i : Fin 4, w = five_family i := by
  obtain ⟨hx, hy, hz, hq, hpr, _⟩ := five_lower w q h
  have hwin := (h (five_vec 1 0 2 1 0) (by unfold five_fits; decide)).mpr
    (by unfold five_game five_wins; decide)
  have hlose := mt (h (five_vec 2 0 0 1 0) (by unfold five_fits; decide)).mp
    (by unfold five_game five_wins; decide)
  simp [five_wins, five_vec] at hwin hlose
  unfold five_total at ht
  have hanchors : w 0 = 20 ∧ w 1 = 13 ∧ w 2 = 12 ∧ q = 72 ∧ w 3 + w 4 = 72 := by
    omega
  have hp : 28 ≤ w 3 ∧ w 3 ≤ 31 := by omega
  let i : Fin 4 := ⟨(w 3 - 28).toNat, by omega⟩
  have hi : (i.val : ℤ) = w 3 - 28 := by
    change ((w 3 - 28).toNat : ℤ) = w 3 - 28
    omega
  refine ⟨by omega, i, ?_⟩
  funext t
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact hanchors.1
  · exact hanchors.2.1
  · exact hanchors.2.2.1
  · change w 3 = 28 + (i.val : ℤ)
    omega
  · change w 4 = 44 - (i.val : ℤ)
    omega

/-- One game on five pairwise distinguishable voter types has exactly four
type-preserving minimum-sum integer representations, all positive, of quota 72
and total weight 256. The background for each pair fits both reserved voters. -/
theorem five_minimum_sum :
    let fits := fun c : Fin 5 → ℕ =>
      c 0 ≤ 3 ∧ c 1 ≤ 4 ∧ c 2 ≤ 6 ∧ c 3 ≤ 1 ∧ c 4 ≤ 1
    let add := fun (c : Fin 5 → ℕ) (a : Fin 5) (t : Fin 5) =>
      c t + if t = a then 1 else 0
    let total := fun w : Fin 5 → ℤ => 3 * w 0 + 4 * w 1 + 6 * w 2 + w 3 + w 4
    let represents := fun (game : (Fin 5 → ℕ) → Prop) (w : Fin 5 → ℤ) (q : ℤ) =>
      ∀ c, fits c →
        (q ≤ w 0 * c 0 + w 1 * c 1 + w 2 * c 2 + w 3 * c 3 + w 4 * c 4 ↔ game c)
    ∃ (game : (Fin 5 → ℕ) → Prop) (family : Fin 4 → Fin 5 → ℤ),
      (∀ a b : Fin 5, a ≠ b → ∃ c,
        fits c ∧ fits (add c a) ∧ fits (add c b) ∧ fits (add (add c a) b) ∧
        ¬ (game (add c a) ↔ game (add c b))) ∧
      Function.Injective family ∧
      (∀ i, (family i 0 = 20 ∧ family i 1 = 13 ∧ family i 2 = 12 ∧
        family i 3 = 28 + (i.val : ℤ) ∧ family i 4 = 44 - (i.val : ℤ)) ∧
        (∀ t, 0 < family i t) ∧ represents game (family i) 72 ∧ total (family i) = 256) ∧
      (∀ (w : Fin 5 → ℤ) (q : ℤ), (∀ t, 0 ≤ w t) → represents game w q →
        256 ≤ total w ∧ (total w = 256 → q = 72 ∧ ∃ i, w = family i)) := by
  refine ⟨five_game, five_family, ?_, five_injective, ?_, ?_⟩
  · exact fun a b hab => ⟨five_background a b, five_separated a b hab⟩
  · exact fun i => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (five_candidates i).1, five_agree i,
      (five_candidates i).2⟩
  · exact fun w q _ h => ⟨(five_lower w q h).2.2.2.2.2, five_exhaustive w q h⟩

end MinRep

#print axioms MinRep.five_minimum_sum
