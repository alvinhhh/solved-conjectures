import StarRamseyForcing

/-! Complete-graph thresholds and explicit colorings avoiding the targets. -/

namespace StarRamsey

/-- The three matchings of the four-clique are 01|23, 02|13 and 03|12. -/
def factor (x y : Fin 4) : Fin 3 :=
  if x.val / 2 = y.val / 2 then 0 else if x.val % 2 = y.val % 2 then 1 else 2

private theorem factor_symmetric : ∀ x y, factor x y = factor y x := by decide

private theorem factor_injective : ∀ v x y, v ≠ x → v ≠ y → factor v x = factor v y →
    x = y := by decide

theorem factor_avoids : IsColoring (complete 4) factor ∧ ¬ HasTarget 3 0 (complete 4) factor := by
  refine ⟨fun x y _ => factor_symmetric x y, ?_⟩
  rintro (⟨v, x, y, hx, hy, hne, _, he⟩ | ⟨v, x, _, _, _, _, hi, _, _⟩)
  · exact hne (factor_injective v x y (of_decide_eq_true hx) (of_decide_eq_true hy) he)
  · exact Nat.not_le_of_lt (factor v x).isLt hi

/-- Two copies of the three matchings, with color 3 across the cut. -/
def splitColor (x y : Fin 8) : Fin 4 :=
  if x.val / 4 = y.val / 4 then
    (factor ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
      ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩).castSucc
  else 3

private theorem split_low : ∀ x y, (splitColor x y).val < 3 ↔ x.val / 4 = y.val / 4 := by
  decide

private theorem split_injective {v x y : Fin 8} (hx : v ≠ x) (hy : v ≠ y)
    (hs : (splitColor v x).val < 3) (he : splitColor v x = splitColor v y) : x = y := by
  have bx := (split_low v x).mp hs
  have by' := (split_low v y).mp (he ▸ hs)
  let pos : Fin 8 → Fin 4 := fun z => ⟨z.val % 4, Nat.mod_lt _ (by decide)⟩
  have unique : ∀ a b : Fin 8, a.val / 4 = b.val / 4 → pos a = pos b → a = b := by
    intro a b hab hp
    have rem : a.val % 4 = b.val % 4 := congrArg Fin.val hp
    omega
  have ex : pos v ≠ pos x := fun e => hx (unique v x bx e)
  have ey : pos v ≠ pos y := fun e => hy (unique v y by' e)
  apply unique x y (bx.symm.trans by')
  apply factor_injective _ _ _ ex ey
  simp only [splitColor, ite_eq_left bx, ite_eq_left by'] at he
  have he' := congrArg Fin.val he
  exact Fin.ext he'

theorem split_avoids : IsColoring (complete 8) splitColor ∧
    ¬ HasTarget 3 1 (complete 8) splitColor := by
  refine ⟨fun x y _ => (show ∀ a b, splitColor a b = splitColor b a by decide) x y, ?_⟩
  rintro (⟨v, x, y, hx, hy, hne, hs, he⟩ | ⟨v, x, y, _, _, _, hi, hv, he⟩)
  · exact hne (split_injective (of_decide_eq_true hx) (of_decide_eq_true hy) hs he)
  · have vx := mt (split_low v x).mpr (Nat.not_lt_of_ge hi)
    have vy := mt (split_low v y).mpr (Nat.not_lt_of_ge (hv ▸ hi))
    have xy := mt (split_low x y).mpr (Nat.not_lt_of_ge (he ▸ hi))
    omega

/-- Pull a coloring back along an injective edge-preserving map. -/
private theorem enlarge {m n s t : ℕ} {G : Graph m} {H : Graph n}
    (h : Forces s t G) (f : Fin m → Fin n) (hi : Function.Injective f)
    (map : ∀ x y, G x y → H (f x) (f y)) : Forces s t H := by
  intro c hc
  have valid : IsColoring G (fun x y => c (f x) (f y)) :=
    fun x y e => hc _ _ (map x y e)
  rcases h _ valid with ⟨v, x, y, hx, hy, ne, low, he⟩ | ⟨v, x, y, hx, hy, e, high, hv, he⟩
  · exact .inl ⟨f v, f x, f y, map _ _ hx, map _ _ hy, fun eq => ne (hi eq), low, he⟩
  · exact .inr ⟨f v, f x, f y, map _ _ hx, map _ _ hy, map _ _ e, high, hv, he⟩

private theorem exact_order {n s t : ℕ} (h : Forces s t (complete (n + 1)))
    (hl : ¬ Forces s t (complete n)) : IsRamseyOrder s t (n + 1) := by
  refine ⟨h, ?_⟩
  intro k hk
  by_contra bad
  have le : k ≤ n := by omega
  have inj : Function.Injective (Fin.castLE le) := by
    intro a b e
    have he := congrArg Fin.val e
    exact Fin.ext he
  apply hl
  refine enlarge (G := complete k) hk (Fin.castLE le) inj ?_
  intro x y e
  exact decide_eq_true (fun eq => (of_decide_eq_true e : x ≠ y) (inj eq))

theorem star_order : IsRamseyOrder 3 0 5 :=
  exact_order (n := 4) three_stars_force_five fun h =>
    factor_avoids.2 (h factor factor_avoids.1)

theorem triangle_order : IsRamseyOrder 0 1 3 := by
  apply exact_order (n := 2)
  · intro c _
    have one : ∀ x y : Fin 1, x = y := by decide
    exact .inr ⟨0, 1, 2, by decide, by decide, by decide, Nat.zero_le _,
      one _ _, one _ _⟩
  · intro h
    rcases h (fun _ _ => 0) (fun _ _ _ => rfl) with
      ⟨_, _, _, _, _, _, low, _⟩ | ⟨v, x, y, hx, hy, e, _, _, _⟩
    · exact Nat.not_lt_zero _ low
    · simp only [complete, decide_eq_true_eq] at hx hy e
      omega

theorem ramsey_order : IsRamseyOrder 3 1 9 := by
  apply exact_order (n := 8)
  · exact enlarge host_forces id (fun _ _ he => he)
      fun x y e => decide_eq_true (host_simple x y e).1
  · exact fun h => split_avoids.2 (h splitColor split_avoids.1)

#print axioms factor_avoids
#print axioms split_avoids
#print axioms star_order
#print axioms triangle_order
#print axioms ramsey_order

end StarRamsey
