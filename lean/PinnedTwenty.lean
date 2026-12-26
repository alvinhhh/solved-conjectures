import PinnedCore

/-! Four pinned cells in a Latin square of order twenty. -/

namespace LatinPin

/-- The five initial digits followed by the even and odd tail digits.
Read decimal digits from least to most significant. -/
private def digits : ℕ → ℕ
  | 5 => 2000310
  | 6 => 425221
  | 7 => 1111102
  | 8 => 4232054
  | 9 => 5343543
  | 10 => 3554435
  | _ => 0

private def offset (r c : Fin 20) : ℕ :=
  let x := (c.val + 15) % 20
  let k := if x < 5 then x else 5 + x % 2
  if 5 ≤ r.val ∧ r.val ≤ 10 then 5 + (digits r.val / 10 ^ k) % 10 else r.val

def twenty (r c : Fin 20) : Fin 20 :=
  ⟨(offset r c + c.val) % 20, Nat.mod_lt _ (by decide)⟩

-- Each certificate stores five bits per entry, low-order entries first.
-- Only the equations proved below are needed from these tables.
private def atIndex (a i : ℕ) : Fin 20 :=
  ⟨((a >>> (5*i)) % 32) % 20, Nat.mod_lt _ (by decide)⟩

private def table (a : ℕ) (i j : Fin 20) : Fin 20 := atIndex a (20*i.val + j.val)
private def rowInv := table 0x4e5183dcd62d4941cc520c41082728c1ee6b16a4a0e629062104139460f7358b5250731483188209ca307b9ac5a928398a420c4104e5183dcd62d4941cc529062082728c1ee6b16a4a0e631483104139460f7358b52507398a4188209ca307b9ac5a92841cc520c4104e5183dcd62d494a9072986408a608c9f06b96c5a4e8310a2180329c22e7b1aa52d264148710c0194e1173d8d6b16a4a0e531062082728c1ee7218951cc3284931440f9360b6354b3a5062144300653845cf7b9ac5a928398a4188209ca3083dcd62d4941cc520c4104e518c1ee6b16a4a0e629062082729460f7358b5250731483104139ca307b9ac5a928398a418820
private def colInv := table 0x4e5183dcd62d464a0e520c41082728c1ee6b169428a731062104139460f7358b5192839483188209ca307b9ac5a50a29cc420c4104e5183dcd62d464a0e531062082728c1ee6b169428a739483104139460f7358b5192829cc4188209ca307b9ac5a50a4a0e520c4104e5183dcd62d46428a731062082728c1ee6b1695250639483104139460f7358b5994941ca4188209ca307b9ac62d2a298e820c4104e5183dcd6b1684a8c539062082728c1ee7358b5212731483104139460f7b9ac5a50a29cc4188209ca3083dcd62d464a0e520c4104e518c1ee6b169428a731062082729460f7358b5192839483104139ca307b9ac5a50a29cc418820

private def atRow (a : ℕ) (r : Fin 20) : Fin 20 := atIndex a r.val

private def chosen := atRow 0x92e0e9c5af625462a0e410061

theorem twenty_latin : Latin twenty := by
  apply latin_of_inverses twenty rowInv colInv
  decide +kernel

theorem twenty_transversal : ∃ t, Transversal twenty t := by
  refine ⟨chosen, transversal_of_inverses twenty chosen (atRow 0x7cdd1641ab925462a0e408c02)
    (atRow 0x51a682be27742446346158809) ?_⟩
  decide +kernel

private def bound (r : Fin 20) := (atRow 0x9ca307b9ac5a94a3a90418820 r).val
private def width (r : Fin 20) := (atRow 0x8451146000000 r).val
private def loss (r c : Fin 20) := bound r - offset r c
private def wraps (r c : Fin 20) := (offset r c + c.val) / 20

theorem twenty_zero (t : Fin 20 → Fin 20) (ht : Transversal twenty t) (i : Fin 20) :
    loss i (t i) = 0 := by
  apply row_maximum twenty bound width loss wraps _ _ _ _ t ht i
  all_goals decide +kernel

def forcedCells : Finset (Fin 20 × Fin 20) := {(5,7), (6,8), (7,5), (8,6)}

theorem twenty_pinned (p : Fin 20 × Fin 20) (hp : p ∈ forcedCells) :
    Pinned twenty p := by
  have unique : ∀ c, loss p.1 c = 0 → c = p.2 := by
    simp [forcedCells] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨twenty_transversal, fun t ht => unique _ (twenty_zero t ht _)⟩

theorem more_than_sixth :
    ∃ L : Fin 20 → Fin 20 → Fin 20, Latin L ∧ (∃ t, Transversal L t) ∧
      ∃ F : Finset (Fin 20 × Fin 20), F.card = 4 ∧ 20 / 6 < F.card ∧
        ∀ p ∈ F, Pinned L p :=
  ⟨twenty, twenty_latin, twenty_transversal, forcedCells, by decide, by decide, twenty_pinned⟩

end LatinPin

#print axioms LatinPin.twenty_latin
#print axioms LatinPin.twenty_transversal
#print axioms LatinPin.twenty_zero
#print axioms LatinPin.twenty_pinned
#print axioms LatinPin.more_than_sixth
