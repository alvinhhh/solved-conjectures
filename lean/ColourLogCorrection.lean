import ColourLogExtension
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Lemma 2 (target correction) and its combination with Lemma 1. -/
namespace ColourFormal
open Classical

variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C}

/-- Move every vertex of `P` that has colour `b` away from `b`. -/
theorem avoid {W : Finset V} (hL : ∀ v ∈ W, 6 ≤ (L v).card) (b : C) (P : Finset V) :
    P ⊆ W → (∀ v ∈ P, dg G W v ≤ 4) → ∀ f : V → C, Proper G L W f →
    ∃ l : List (V × C), Valid G L W f l ∧
      (∀ v, cnt v l ≤ if v ∈ P ∧ f v = b then 1 else 0) ∧ ∀ v ∈ P, run f l v ≠ b := by
  induction P using Finset.induction_on with
  | empty => intro _ _ f _; exact ⟨[], trivial, by simp, by simp⟩
  | insert x P hx ih =>
    intro hPW hd f hf
    have hxW := hPW (Finset.mem_insert_self x P)
    obtain ⟨l, hl, hc, hb⟩ := ih (fun v hv => hPW (Finset.mem_insert_of_mem hv))
      (fun v hv => hd v (Finset.mem_insert_of_mem hv)) f hf
    have hx0 : cnt x l = 0 := by have := hc x; simpa [hx] using this
    by_cases hxb : f x = b
    · set f₁ := run f l with hf₁
      have hf₁x : f₁ x = b := by rw [hf₁, run_eq_of_cnt hx0, hxb]
      obtain ⟨a, haL, hab, haN, -⟩ := exists_colour (L x) (hL x hxW) (f₁ x)
        ((nb G W x).image f₁) [] 0
        (by have := Finset.card_image_le (s := nb G W x) (f := f₁)
            have := hd x (Finset.mem_insert_self x P); unfold dg at this; omega)
      have haN' : ∀ u ∈ W, G.Adj x u → f₁ u ≠ a := by
        intro u hu hvu h1
        exact haN (Finset.mem_image.mpr ⟨u, by simp [hu, hvu], h1⟩)
      refine ⟨l ++ [(x, a)], valid_append hl ⟨⟨hxW, haL, haN'⟩, trivial⟩, ?_, ?_⟩
      · intro v
        rw [cnt_append, cnt_cons, cnt_nil]
        by_cases h1 : x = v
        · subst h1; simp [hx0, hxb]
        · have := hc v
          simpa [h1, Ne.symm h1] using this
      · intro v hv
        rw [run_append]
        by_cases h1 : v = x
        · subst h1; simpa [run, ← hf₁x] using hab
        · simpa [run, h1] using hb v (Finset.mem_of_mem_insert_of_ne hv h1)
    · refine ⟨l, hl, ?_, ?_⟩
      · intro v
        have := hc v
        by_cases h1 : v = x
        · subst h1; simp [hx0]
        · simpa [h1] using this
      · intro v hv
        by_cases h1 : v = x
        · subst h1; rwa [run_eq_of_cnt hx0]
        · exact hb v (Finset.mem_of_mem_insert_of_ne hv h1)

/-- **Lemma 2** (target correction). -/
theorem correction {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (hd : ∀ v ∈ H, dg G W v ≤ 4) {γ β : V → C} (hγ : Proper G L W γ) (hβ : Proper G L W β)
    (hoff : ∀ v ∈ W, v ∉ H → γ v = β v) :
    ∃ l : List (V × C), Valid G L W γ l ∧ (∀ v, v ∉ H → cnt v l = 0) ∧
      (∀ v ∈ H, run γ l v = β v) ∧ ∀ v ∈ H, cnt v l ≤ dg G H v + 1 := by
  suffices h : ∀ T : Finset V, T ⊆ H → ∃ l : List (V × C), Valid G L W γ l ∧
      (∀ v, v ∉ H → cnt v l = 0) ∧ (∀ v ∈ T, run γ l v = β v) ∧
      ∀ v, cnt v l ≤ dg G T v + if v ∈ T then 1 else 0 by
    obtain ⟨l, h1, h2, h3, h4⟩ := h H subset_rfl
    exact ⟨l, h1, h2, h3, fun v hv => by simpa [hv] using h4 v⟩
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨[], trivial, by simp, by simp, by simp⟩
  | insert x T hx ih =>
    intro hT
    have hxH := hT (Finset.mem_insert_self x T)
    have hxW := hHW hxH
    obtain ⟨l, hl, hl0, hlT, hlc⟩ := ih (fun v hv => hT (Finset.mem_insert_of_mem hv))
    set f := run γ l with hfdef
    have hf : Proper G L W f := hl.proper hγ
    have hfoff : ∀ v ∈ W, v ∉ H → f v = β v := fun v hv hvH => by
      rw [hfdef, run_eq_of_cnt (hl0 v hvH), hoff v hv hvH]
    obtain ⟨l₁, hl₁, hc₁, hb₁⟩ := avoid hL (β x) (nb G H x)
      (fun v hv => hHW (mem_nb.mp hv).1) (fun v hv => hd v (mem_nb.mp hv).1) f hf
    have hxb : ∀ u ∈ W, G.Adj x u → run f l₁ u ≠ β x := by
      intro u hu hxu
      by_cases huH : u ∈ H
      · exact hb₁ u (by simp [huH, hxu])
      · have : cnt u l₁ = 0 := by simpa [huH] using hc₁ u
        rw [run_eq_of_cnt this, hfoff u hu huH]
        exact hβ.2 u hu x hxW hxu.symm
    have hdgT : ∀ v, dg G (insert x T) v = dg G T v + if G.Adj v x then 1 else 0 := by
      intro v
      unfold dg nb
      rw [Finset.filter_insert]
      by_cases h : G.Adj v x
      · simp [h, hx]
      · simp [h]
    have hTc : ∀ v ∈ T, cnt v l₁ = 0 := by
      intro v hv
      have := hc₁ v
      rw [ite_eq_right_of_eq_false] at this
      · omega
      · simp only [eq_iff_iff, iff_false, not_and, mem_nb]
        rintro ⟨hvH, hxv⟩ h1
        rw [hlT v hv] at h1
        exact hβ.2 x hxW v (hHW hvH) hxv h1.symm
    refine ⟨l ++ (l₁ ++ [(x, β x)]), valid_append hl (valid_append hl₁
      ⟨⟨hxW, hβ.1 x hxW, hxb⟩, trivial⟩), ?_, ?_, ?_⟩
    · intro v hv
      rw [cnt_append, cnt_append, cnt_cons, cnt_nil, hl0 v hv]
      have h1 : cnt v l₁ = 0 := by simpa [hv] using hc₁ v
      have h2 : x ≠ v := by rintro rfl; exact hv hxH
      simp [h1, h2]
    · intro v hv
      rw [run_append, run_append]
      by_cases h1 : v = x
      · subst h1; simp [run]
      · have hvT := Finset.mem_of_mem_insert_of_ne hv h1
        simp only [run, Function.update_of_ne h1]
        rw [← hfdef, run_eq_of_cnt (hTc v hvT), hlT v hvT]
    · intro v
      rw [cnt_append, cnt_append, cnt_cons, cnt_nil, hdgT]
      have h1 := hlc v
      by_cases h2 : v = x
      · subst h2
        have h3 : cnt v l₁ = 0 := by simpa using hc₁ v
        simp [hx, h3] at h1 ⊢; omega
      · by_cases h4 : v ∈ T
        · simp [h4, hTc v h4, Ne.symm h2] at h1 ⊢; omega
        · have h5 := hc₁ v
          have h6 : cnt v l₁ ≤ if G.Adj v x then 1 else 0 := by
            by_cases h7 : G.Adj v x
            · simp only [h7, ite_true]; split_ifs at h5 <;> omega
            · have : ¬ G.Adj x v := fun h => h7 h.symm
              simpa [h7, this] using h5
          simp [h4, h2, Ne.symm h2] at h1 ⊢; omega

/-- Events of `v` are bounded by the moves of its neighbours. -/
theorem ev_length_le {W : Finset V} {f : V → C} {l : List (V × C)} (hl : Valid G L W f l)
    (v : V) : (ev G l v).length ≤ ∑ u ∈ nb G W v, cnt u l := by
  induction l generalizing f with
  | nil => simp [ev]
  | cons q l ih =>
    obtain ⟨x, b⟩ := q
    have h1 := ih hl.2
    simp only [cnt_cons, Finset.sum_add_distrib, ev_cons]
    by_cases hx : G.Adj x v
    · have : x ∈ nb G W v := by simp [hl.1.1, hx.symm]
      have h2 : ∑ u ∈ nb G W v, (if x = u then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq]; simp [this]
      simp only [hx, ite_true, List.length_cons, h2]; omega
    · simp only [hx, ite_false]; omega

/-- Lemmas 1 and 2 combined: a sequence off `H` from `α` to `β` extends to `W`. -/
theorem extend_to {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (p m : V → ℕ) (par : V → V) (hd : ∀ v ∈ H, dg G W v ≤ 4)
    (hpar : ∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v))
    {α β : V → C} {l : List (V × C)} (hα : Proper G L W α) (hβ : Proper G L W β)
    (hl : Valid G L (W \ H) α l) (hend : ∀ v ∈ W \ H, run α l v = β v)
    (hm : ∀ v ∈ H, ∑ u ∈ nb G (W \ H) v, cnt u l ≤ m v)
    (hp : ∀ v ∈ H, (5 - dg G W v + 1) * p v ≤ m v) :
    ∃ l' : List (V × C), Valid G L W α l' ∧ (∀ v ∈ W, run α l' v = β v) ∧
      (∀ v, v ∉ H → cnt v l' = cnt v l) ∧
      ∀ v ∈ H, ∃ n, cnt v l' ≤ n + ∑ u ∈ H.filter (fun u => par u = v), p u + dg G H v + 1 ∧
        (5 - dg G W v) * n + p v + 1 ≤
          m v + ∑ u ∈ H.filter (fun u => par u = v), p u + (5 - dg G W v) ∧
        (m v = 0 → n = 0) := by
  obtain ⟨l₁, hl₁, hr₁, hc₁⟩ := extension hHW hL p m par hd hpar hα hl
    (fun v hv => (ev_length_le hl v).trans (hm v hv)) hp
  obtain ⟨l₂, hl₂, h0, hr₂, hc₂⟩ := correction hHW hL hd (hl₁.proper hα) hβ
    (fun v hv hvH => by rw [(hr₁ v hvH).2, hend v (by simp [hv, hvH])])
  refine ⟨l₁ ++ l₂, valid_append hl₁ hl₂, ?_, ?_, ?_⟩
  · intro v hv
    rw [run_append]
    by_cases hvH : v ∈ H
    · exact hr₂ v hvH
    · rw [run_eq_of_cnt (h0 v hvH), (hr₁ v hvH).2, hend v (by simp [hv, hvH])]
  · intro v hv
    rw [cnt_append, h0 v hv, (hr₁ v hv).1]; rfl
  · intro v hv
    obtain ⟨n, h1, h2, h3⟩ := hc₁ v hv
    have := hc₂ v hv
    exact ⟨n, by rw [cnt_append]; omega, h2, h3⟩

end ColourFormal

#print axioms ColourFormal.avoid
#print axioms ColourFormal.correction
#print axioms ColourFormal.ev_length_le
#print axioms ColourFormal.extend_to
