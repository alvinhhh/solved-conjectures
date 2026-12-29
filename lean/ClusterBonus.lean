import ClusterEvents

/-! A distinguished anchor is unnecessary when the other anchors
and all three of its spokes have arrived. -/
namespace Cluster
noncomputable section
open Finset

variable {k : ℕ} {b : ℝ} {w : Fin k → ℝ}

def bump (n : ℕ) (b a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => delay x b n
  | s+1, x => bump n b a s x - bump n b a s (x+a)

theorem marked_insert (i : Fin k) (F : Finset (Label k)) (s : Finset (Fin 3)) (j : Fin 3) :
    marked i F (insert j s) = marked i F s - marked i (insert (i,some j) F) s := by
  funext R
  by_cases h : (i,some j) ∈ R <;> simp [marked, gate, h, insert_subset_iff]

theorem marked_cost (hp : Valid (weight b w)) (hb : 0 < b)
    (i : Fin k) (s : Finset (Fin 3)) (F : Finset (Label k))
    (hf : 0 < ∑ l ∈ F, weight b w l) (ho : ∀ l ∈ F, l.1 = i)
    (hs : ∀ j ∈ s, (i,some j) ∉ F) :
    Cost (weight b w) (marked i F s)
      (bump (k-1) b (w i) s.card (∑ l ∈ F, weight b w l)) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have hm : ∀ j ∈ univ.erase i, ∑ l ∈ anchors j, weight b w l = b :=
      fun j _ => by simp [anchors, weight]
    have hd : ∀ j ∈ univ.erase i, Disjoint F (anchors j) := by
      intro j hj
      exact Finset.disjoint_singleton_right.mpr fun h =>
        (mem_erase.mp hj).1 (ho (j,none) h)
    have h := gate_cost hp hb.le (univ.erase i) hm
      (fun j _ l _ => disjoint_anchors j l) F hf hd
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
    rw [card_empty, bump, show marked i F ∅ = gate F anchors (univ.erase i)
      by funext R; simp [marked]]
    exact h
  | @insert j s hj ih =>
    have hs' : ∀ t ∈ s, (i,some t) ∉ F := fun t ht => hs t (mem_insert_of_mem ht)
    have he : ∑ l ∈ insert (i,some j) F, weight b w l =
        (∑ l ∈ F, weight b w l) + w i := by
      rw [sum_insert (hs j (mem_insert_self _ _)), weight, add_comm]
    have h' : 0 < ∑ l ∈ insert (i,some j) F, weight b w l :=
      he.symm ▸ add_pos_of_pos_of_nonneg hf (show 0 ≤ w i from hp.1 (i,some j))
    have h := ih (insert (i,some j) F) h' (by
      intro l hl
      rcases mem_insert.mp hl with rfl|h
      · rfl
      · exact ho l h) (by
      intro t ht ht'
      rcases mem_insert.mp ht' with heq|h
      · have e : t = j := Option.some.inj (congrArg Prod.snd heq)
        exact hj (e ▸ ht)
      · exact hs' t ht h)
    rw [he] at h
    rw [marked_insert, card_insert_of_notMem hj, bump]
    exact (ih F hf ho hs').sub h

theorem bonus_cost (hp : Valid (weight b w)) (hb : 0 < b) (i : Fin k) :
    Cost (weight b w) (bonus i) (bump (k-1) b (w i) 3 b) := by
  have h := marked_cost hp hb i univ (anchors i)
    (by simpa [anchors, weight] using hb)
    (by simp [anchors]) (by simp [anchors])
  simpa [bonus, anchors, weight] using h

/-- Here n counts the other anchors. -/
def gain (n : ℕ) : ℝ :=
  1 - 3*(n+2 : ℝ)*delay (4/3) 1 n + 3*(n+2 : ℝ)*delay (5/3) 1 n

theorem bump_expand (n : ℕ) (b : ℝ) :
    bump n b (b/3) 3 b =
      delay b b n - 3*delay (b*(4/3)) b n + 3*delay (b*(5/3)) b n - delay (b+b) b n := by
  simp only [bump]
  rw [show b+b/3+b/3+b/3 = b+b by ring, show b+b/3+b/3 = b*(5/3) by ring,
    show b+b/3 = b*(4/3) by ring]
  ring

theorem gain_eq (n : ℕ) (hb : b = 1/((n:ℝ)+2)) :
    bump n b (b/3) 3 b = gain n := by
  have h : 0 < b := by rw [hb]; positivity
  have hd := delay_sub h h.le n
  rw [delay_self h (n+1), Nat.cast_succ] at hd
  have hi : ((n:ℝ) + 1 + 1)⁻¹ / b = 1 := by
    rw [hb, show (n:ℝ)+1+1 = n+2 by ring, one_div, div_self (by positivity)]
  rw [hi] at hd
  rw [bump_expand, delay_scale h (by norm_num : (0:ℝ) < 4/3),
    delay_scale h (by norm_num : (0:ℝ) < 5/3), gain]
  simp only [div_eq_mul_inv]
  rw [show b⁻¹ = (n:ℝ)+2 by rw [hb, one_div, inv_inv]]
  linarith only [hd]

theorem delay_ratio (n : ℕ) :
    (2*((n:ℝ)+1)+3) * delay (5/3) 1 n ≤ ((n:ℝ)+1+3) * delay (4/3) 1 n := by
  induction n with
  | zero => norm_num [delay]
  | succ n ih =>
    have hd := delay_pos (by norm_num : (0:ℝ) < 5/3) (by norm_num : (0:ℝ) < 1) n
    rw [Nat.cast_succ, delay, delay, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1+3)
    have hl := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ ((n:ℝ)+1)*((n:ℝ)+1+4)*(5/3+((n:ℝ)+1)) by positivity)
    have hs : 0 ≤ 2*((n:ℝ)+1)^2*((n:ℝ)+2)*delay (5/3) 1 n := by positivity
    linarith only [hl,hs]

theorem gain_inc (n : ℕ) : gain n ≤ gain (n+1) := by
  have he : gain (n+1) - gain n =
      (((n:ℝ)+1+4)*delay (4/3) 1 (n+1) - (2*((n:ℝ)+1)+5)*delay (5/3) 1 (n+1)) /
        ((n:ℝ)+1) := by
    simp only [gain, Nat.cast_succ, delay]
    field_simp
    ring
  rw [← sub_nonneg, he]
  apply div_nonneg _ (by positivity)
  have ht := delay_ratio (n+1)
  rw [Nat.cast_succ] at ht
  linarith only [ht]

theorem gain_lower {n : ℕ} (h : 1 ≤ n) : 37/280 ≤ gain n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [gain, delay]
  | succ n _ ih => exact ih.trans (gain_inc n)

end
end Cluster
