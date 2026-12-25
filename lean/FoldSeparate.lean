import FoldProfiles

/-! A separate parametrization when each strip must decrease by itself. -/
namespace FoldGap

theorem good_unforced {d : Nat} {r : Word d} (hr : good r) (s : Word d) (j : Fin d) :
    forced r s j = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (forced_le_iff _ _ _ _).mpr
  rintro ⟨hj, i, hi, hm, _⟩
  have hg := hr i hi
  omega

theorem decreasing_residues {d : Nat} (a : Word d) :
    decreasing a ↔ good (residues a) := by
  rw [← decreasing_join (residues a) (periods a), join_split]

theorem separate_plane {d : Nat} {a b : Word d} (ha : decreasing a) (hb : decreasing b) :
    plane a b := by
  have h := (decreasing_residues a).mp ha
  have k := (decreasing_residues b).mp hb
  have hp := (plane_criterion (residues a) (residues b) (periods a) (periods b)).mpr
    ⟨fun j => by rw [good_unforced k]; exact Nat.zero_le _,
     fun j => by rw [good_unforced h]; exact Nat.zero_le _⟩
  rwa [join_split, join_split] at hp

abbrev SeparateData (d : Nat) := {r : Word d // small r ∧ good r} × Word d

def separateBuild {d : Nat} (p : SeparateData d) : Word d := join p.1.val p.2

def separateSplit {d : Nat} (a : Word d) (h : decreasing a) : SeparateData d :=
  (⟨residues a, residues_small a, (decreasing_residues a).mp h⟩, periods a)

theorem separate_valid {d : Nat} (p : SeparateData d) : decreasing (separateBuild p) :=
  (decreasing_join _ _).mpr p.1.property.2

theorem separate_restore {d : Nat} (a : Word d) (h : decreasing a) :
    separateBuild (separateSplit a h) = a := join_split a

theorem separate_unique {d : Nat} {p q : SeparateData d}
    (h : separateBuild p = separateBuild q) : p = q := by
  unfold separateBuild at h
  have hr := congrArg residues h
  have hu := congrArg periods h
  rw [residues_join p.1.property.1, residues_join q.1.property.1] at hr
  rw [periods_join p.1.property.1, periods_join q.1.property.1] at hu
  exact Prod.ext (Subtype.ext hr) hu

def separateSize {d : Nat} (p q : SeparateData d) : Nat :=
  d*d + weight p.1.val + weight q.1.val + 2*d*(weight p.2 + weight q.2)

theorem separate_cells {d : Nat} (p q : SeparateData d) :
    cells (separateBuild p) (separateBuild q) = separateSize p q :=
  cells_join _ _ _ _

/-- Each side independently uses a good residue word and an unrestricted word. -/
theorem separate_fixed_size {d : Nat} (a b : Word d) (n : Nat) :
    decreasing a ∧ decreasing b ∧ cells a b = n ↔
      ∃ p q : SeparateData d, separateBuild p = a ∧ separateBuild q = b ∧
        separateSize p q = n ∧
        ∀ x y : SeparateData d, separateBuild x = a → separateBuild y = b → x = p ∧ y = q := by
  constructor
  · rintro ⟨ha,hb,hn⟩
    refine ⟨separateSplit a ha, separateSplit b hb, separate_restore a ha,
      separate_restore b hb, ?_, ?_⟩
    · rw [← separate_cells, separate_restore, separate_restore, hn]
    · intro x y hx hy
      exact ⟨separate_unique (hx.trans (separate_restore a ha).symm),
        separate_unique (hy.trans (separate_restore b hb).symm)⟩
  · rintro ⟨p,q,rfl,rfl,hn,_⟩
    exact ⟨separate_valid p, separate_valid q, (separate_cells p q).trans hn⟩

end FoldGap
