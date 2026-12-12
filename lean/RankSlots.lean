import RankCore

namespace RankKernel

variable {F J : Type*} [Field F] {s : Finset J} {f : J → Equiv.Perm F} {i : J}

/-- A zero-preserving change of symbols that vanishes on the same words
preserves every additive relation at an individual coordinate. -/
private theorem slots_eq (hs : 3 ≤ s.card) (hi : i ∈ s) (hf : ∀ j, f j 0 = 0)
    (g : J → F → F) (hg : ∀ j, g j 0 = 0)
    (hzero : ∀ w : J → F, check s f w = 0 → ∑ j ∈ s, g j (w j) = 0)
    (x y z : F) (he : f i x + f i y = f i z) : g i x + g i y = g i z := by
  classical
  have hcard : 1 < (s.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard
  have hji := (Finset.mem_erase.mp hj).1
  have hki := (Finset.mem_erase.mp hk).1
  have hk' := Finset.mem_erase.mpr ⟨hjk.symm, hk⟩
  let word (u v r : F) (l : J) := if l = i then u else if l = j then v else if l = k then r else 0
  have eval (p : J → F → F) (hp : ∀ l, p l 0 = 0) (u v r : F) :
      ∑ l ∈ s, p l (word u v r l) = p i u + (p j v + p k r) := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj,
      Finset.sum_eq_single_of_mem k hk']
    · simp [word, hji, hki, hjk.symm]
    · intro l hl hlk
      obtain ⟨hlj, hli, _⟩ := Finset.mem_erase.mp hl |>.imp_right Finset.mem_erase.mp
      simp [word, hli, hlj, hlk, hp]
  have transfer (u v r : F) (hu : f i u + (f j v + f k r) = 0) :
      g i u + (g j v + g k r) = 0 := by
    rw [← eval g hg]
    apply hzero
    unfold check
    exact (eval (fun l => f l) hf u v r).trans hu
  let b := (f j).symm (-f i x)
  let c := (f k).symm (-f i y)
  have hx := transfer x b 0 (by simp [b, hf])
  have hy := transfer y 0 c (by simp [c, hf])
  have hz := transfer z b c (by simp [b, c, ← neg_add, he])
  rw [hg, add_zero] at hx
  rw [hg, zero_add] at hy
  rw [eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy,
    eq_neg_of_add_eq_zero_left hz, neg_add]

theorem scale_eq (hs : 3 ≤ s.card) (hi : i ∈ s) (hf : ∀ j, f j 0 = 0)
    (hsc : ∀ w : J → F, check s f w = 0 → ∀ a : F, check s f (a • w) = 0)
    (x y z a : F) (he : f i x + f i y = f i z) :
    f i (a * x) + f i (a * y) = f i (a * z) := by
  exact slots_eq hs hi hf (fun j u => f j (a * u)) (by simp [hf])
    (fun w hw => hsc w hw a) x y z he

theorem translate_eq (hs : 3 ≤ s.card) (hi : i ∈ s) (hf : ∀ j, f j 0 = 0)
    (h : J → F) (hhi : h i ≠ 0)
    (htr : ∀ w : J → F, check s f w = 0 → ∀ a : F, check s f (w + a • h) = 0)
    (x y z a : F) (he : f i x + f i y = f i z) :
    f i (x + a) + f i (y + a) = f i (z + a) + f i a := by
  let t := a / h i
  have ht : t * h i = a := div_mul_cancel₀ a hhi
  have h0 : check s f 0 = 0 := by simp [check, hf]
  have hshift : check s f (t • h) = 0 := by simpa using htr 0 h0 t
  let g (j : J) (u : F) := f j (u + t * h j) - f j (t * h j)
  have hzero (w : J → F) (hw : check s f w = 0) : ∑ j ∈ s, g j (w j) = 0 := by
    unfold g
    rw [Finset.sum_sub_distrib]
    change check s f (w + t • h) - check s f (t • h) = 0
    rw [htr w hw t, hshift, sub_self]
  have hadd := slots_eq hs hi hf g (by simp [g]) hzero x y z he
  simp only [g, ht] at hadd
  rw [sub_add_sub_comm, ← sub_sub, sub_left_inj, sub_eq_iff_eq_add] at hadd
  exact hadd

end RankKernel
