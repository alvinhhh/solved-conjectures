import DisjointBasic

namespace DisjointFactors

private theorem prod_bounds {l : List ℕ} (h : ∀ a ∈ l, 1 < a) :
    0 < l.prod ∧ (l ≠ [] → 1 < l.prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := (ih (fun b hb => h b (List.mem_cons_of_mem a hb))).1
    have hprod := Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a hl)
    rw [List.prod_cons]
    exact ⟨by omega, fun _ => hprod⟩

private theorem sum_lt_mul_or_twos {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    a + b < a * b ∨ (a = 2 ∧ b = 2) := by
  by_cases hb' : b = 2
  · subst b
    rw [Nat.mul_two]
    omega
  · have h₁ := Nat.mul_le_mul_left a (show 3 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_right b (show 2 ≤ a from ha)
    omega

/-- The preceding factors have product p and sum used. If they are equal,
the next factor needs at least one more factor after it. -/
private theorem room_tail {l : List ℕ} (h : ∀ a ∈ l, 1 < a)
    {p used : ℕ} (hp : 4 ≤ p) (hu : used ≤ p) (hs : used < p ∨ 2 ≤ l.length) :
    Room (p * l.prod) used l := by
  induction l generalizing p used with
  | nil => exact True.intro
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, 1 < b := fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨hpos, hgt⟩ := prod_bounds hl
    have hroom : used < p * l.prod := by
      rcases hs with hs | hs
      · exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right p hpos)
      · have hne : l ≠ [] := by
          intro he
          simp [he] at hs
        have hmul := Nat.mul_le_mul_left p (show 2 ≤ l.prod from hgt hne)
        omega
    rw [List.prod_cons, ← Nat.mul_assoc, Room]
    constructor
    · rw [Nat.mul_comm p a, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hroom (by omega)
    · have hstep : p + a < p * a := (sum_lt_mul_or_twos (by omega) ha).resolve_right
        (by omega)
      exact ih hl (p := p * a) (by omega) (by omega) (Or.inl (by omega))

theorem room_or_exception {l : List ℕ} (hlen : 3 ≤ l.length) (h : ∀ a ∈ l, 1 < a) :
    Room l.prod 0 l ∨ ∃ c, 1 < c ∧ l = [2,2,c] := by
  match l with
  | [] | [_] | [_, _] => simp at hlen
  | a :: b :: c :: t =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have ht : ∀ x ∈ c :: t, 1 < x := fun x hx =>
      h x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    have hp : 4 ≤ a * b := Nat.mul_le_mul (show 2 ≤ a from ha) (show 2 ≤ b from hb)
    have hpair := sum_lt_mul_or_twos ha hb
    by_cases hs : a + b < a * b ∨ 2 ≤ (c :: t).length
    · left
      have hgt := (prod_bounds ht).2 (by simp)
      have hmul := Nat.mul_le_mul_left a (show 2 ≤ (c :: t).prod from hgt)
      have hroom : a < a * (c :: t).prod := by omega
      rw [List.prod_cons, List.prod_cons, ← Nat.mul_assoc, Room, Nat.mul_zero,
        Nat.zero_add, Room]
      refine ⟨Nat.mul_pos (by omega) (by omega), ?_, room_tail ht hp (by omega) hs⟩
      rw [Nat.mul_comm a b, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hroom (by omega)
    · right
      obtain ⟨rfl, rfl⟩ := hpair.resolve_left (fun hlt => hs (Or.inl hlt))
      cases t with
      | nil => exact ⟨c, hc, rfl⟩
      | cons d t => exact (hs (Or.inr (by simp))).elim

end DisjointFactors
