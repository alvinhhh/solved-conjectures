import ColourLogBasic
import Mathlib.Data.Finset.Lattice.Fold

/-! Lemma W: disjoint time windows along the edges `v - par v`. -/
namespace ColourFormal
open Classical
variable {V : Type*}

/-- number of elements of `E` in the half-open window `[lo, hi)` -/
def wc (E : Finset ℕ) (lo hi : ℕ) : ℕ := (E.filter (fun s => lo ≤ s ∧ s < hi)).card

theorem wc_succ (E : Finset ℕ) (lo hi s : ℕ) :
    wc E (max lo s) hi ≤ wc E (max lo (s + 1)) hi + 1 := by
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le s _)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_filter] at ht ⊢
  by_cases h : t = s
  · exact Or.inl h
  · exact Or.inr ⟨ht.1, by omega, ht.2.2⟩

theorem wc_split (E : Finset ℕ) (lo hi s : ℕ) :
    wc E lo hi ≤ wc E (max lo s) hi + wc E lo (min hi s) := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro t ht
  simp only [Finset.mem_union, Finset.mem_filter] at ht ⊢
  by_cases h : s ≤ t
  · exact Or.inl ⟨ht.1, by omega, ht.2.2⟩
  · exact Or.inr ⟨ht.1, ht.2.1, by omega⟩

/-- One cut serves two vertices: each keeps at least half of its events. -/
theorem cut (E F : Finset ℕ) (a b a' b' : ℕ) : ∃ s,
    (wc E a b + 1 ≤ 2 * (wc E (max a s) b + 1) ∧
      wc F a' b' + 1 ≤ 2 * (wc F a' (min b' s) + 1)) ∨
    (wc F a' b' + 1 ≤ 2 * (wc F (max a' s) b' + 1) ∧
      wc E a b + 1 ≤ 2 * (wc E a (min b s) + 1)) := by
  by_cases hA : wc E a b + 1 ≤ 2 * (wc E (max a (b + b')) b + 1)
  · refine ⟨b + b', Or.inl ⟨hA, ?_⟩⟩
    rw [min_eq_left (by omega)]; omega
  by_cases hB : wc F a' b' + 1 ≤ 2 * (wc F (max a' (b + b')) b' + 1)
  · refine ⟨b + b', Or.inr ⟨hB, ?_⟩⟩
    rw [min_eq_left (by omega)]; omega
  have key : ∃ s, (wc E a b + 1 ≤ 2 * (wc E (max a s) b + 1) ∨
      wc F a' b' + 1 ≤ 2 * (wc F (max a' s) b' + 1)) ∧
      ¬ (wc E a b + 1 ≤ 2 * (wc E (max a (s + 1)) b + 1) ∨
      wc F a' b' + 1 ≤ 2 * (wc F (max a' (s + 1)) b' + 1)) := by
    by_contra h
    push Not at h
    have : ∀ s, (wc E a b + 1 ≤ 2 * (wc E (max a s) b + 1) ∨
        wc F a' b' + 1 ≤ 2 * (wc F (max a' s) b' + 1)) := by
      intro s
      induction s with
      | zero => left; simp
      | succ s ih => exact h s ih
    rcases this (b + b') with h | h
    · exact hA h
    · exact hB h
  obtain ⟨s, h1, h2⟩ := key
  push Not at h2
  have e1 := wc_succ E a b s
  have e2 := wc_split E a b s
  have f1 := wc_succ F a' b' s
  have f2 := wc_split F a' b' s
  refine ⟨s, ?_⟩
  rcases h1 with h1 | h1
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

/-- number of edges `u - par u`, `u ∈ T`, at `v` -/
noncomputable def edg (par : V → V) (T : Finset V) (v : V) : ℕ :=
  (T.filter (fun u => u = v)).card + (T.filter (fun u => par u = v)).card

/-- **Lemma W** (windows). -/
theorem windows (E : V → Finset ℕ) (par : V → V) (T : Finset V) :
    (∀ v ∈ T, par v ≠ v) → ∃ lo hi : V → ℕ,
      (∀ v ∈ T, hi v ≤ lo (par v) ∨ hi (par v) ≤ lo v) ∧
      ∀ v, (E v).card + 1 ≤ (wc (E v) (lo v) (hi v) + 1) * 2 ^ edg par T v := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, fun v => (E v).sup id + 1, by simp, fun v => ?_⟩
    have : wc (E v) 0 ((E v).sup id + 1) = (E v).card :=
      congrArg Finset.card (Finset.filter_true_of_mem fun s hs =>
        ⟨Nat.zero_le _, Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)⟩)
    simp only [this]; simp [edg]
  | insert x T hx ih =>
    intro hT
    obtain ⟨lo, hi, h1, h2⟩ := ih fun v hv => hT v (Finset.mem_insert_of_mem hv)
    have hw : par x ≠ x := hT x (Finset.mem_insert_self _ _)
    suffices h : ∃ lo₁ hi₁ : V → ℕ, (∀ v, lo v ≤ lo₁ v) ∧ (∀ v, hi₁ v ≤ hi v) ∧
        (hi₁ x ≤ lo₁ (par x) ∨ hi₁ (par x) ≤ lo₁ x) ∧
        ∀ v, wc (E v) (lo v) (hi v) + 1 ≤ (wc (E v) (lo₁ v) (hi₁ v) + 1) *
          2 ^ (if v = x ∨ v = par x then 1 else 0) by
      obtain ⟨lo₁, hi₁, a1, a2, a3, a4⟩ := h
      refine ⟨lo₁, hi₁, ?_, fun v => ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact a3
        · have b1 := a1 v; have b2 := a1 (par v); have b3 := a2 v; have b4 := a2 (par v)
          rcases h1 v hv with h | h
          · left; omega
          · right; omega
      · have hdeg : edg par (insert x T) v = (if v = x ∨ v = par x then 1 else 0) +
            edg par T v := by
          unfold edg
          rw [Finset.filter_insert, Finset.filter_insert]
          by_cases c1 : x = v
          · subst c1; simp [hw, hx]; omega
          · by_cases c2 : par x = v
            · subst c2; simp [hw.symm, hx]; omega
            · simp [c1, c2, Ne.symm c1, Ne.symm c2]
        rw [hdeg, pow_add, ← mul_assoc]
        exact (h2 v).trans (Nat.mul_le_mul_right _ (a4 v))
    obtain ⟨s, hs⟩ := cut (E x) (E (par x)) (lo x) (hi x) (lo (par x)) (hi (par x))
    have up : ∀ (f : V → ℕ) (z : V) (a : ℕ), f z ≤ a → ∀ v, f v ≤ Function.update f z a v := by
      intro f z a h v
      by_cases hv : v = z
      · subst hv; simpa using h
      · simp [hv]
    have dn : ∀ (f : V → ℕ) (z : V) (a : ℕ), a ≤ f z → ∀ v, Function.update f z a v ≤ f v := by
      intro f z a h v
      by_cases hv : v = z
      · subst hv; simpa using h
      · simp [hv]
    rcases hs with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · refine ⟨Function.update lo x (max (lo x) s),
        Function.update hi (par x) (min (hi (par x)) s), up _ _ _ (le_max_left _ _),
        dn _ _ _ (min_le_left _ _), Or.inr (by simp), fun v => ?_⟩
      by_cases c1 : v = x
      · subst c1; simp [hw.symm]; omega
      · by_cases c2 : v = par x
        · subst c2; simp [hw]; omega
        · simp [c1, c2]
    · refine ⟨Function.update lo (par x) (max (lo (par x)) s),
        Function.update hi x (min (hi x) s), up _ _ _ (le_max_left _ _),
        dn _ _ _ (min_le_left _ _), Or.inl (by simp), fun v => ?_⟩
      by_cases c1 : v = x
      · subst c1; simp [hw.symm]; omega
      · by_cases c2 : v = par x
        · subst c2; simp [hw]; omega
        · simp [c1, c2]

end ColourFormal

#print axioms ColourFormal.wc
#print axioms ColourFormal.wc_succ
#print axioms ColourFormal.wc_split
#print axioms ColourFormal.cut
#print axioms ColourFormal.edg
#print axioms ColourFormal.windows
