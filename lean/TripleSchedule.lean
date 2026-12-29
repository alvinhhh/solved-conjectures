import PoolTripleBoundary

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame

/-- With a nonempty reserve R, using x singleton openings and e
inner moves exhausts a pool of u-1 when x+2e = u. -/
theorem spend (s : Scores) (u x e : ℕ) (R : Parts) (hr : Good R) (hne : R ≠ 0)
    (hu : 1 ≤ u) (bal : x + 2*e = u) :
    1 + s.A (board x R) (u-1) ≤ x + e + s.B R 0 := by
  have h : Good (board x R) := by
    intro r hm
    rw [board, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with ⟨_, rfl⟩ | h
    · omega
    · exact hr r h
  have he := (play_schedule s (pool_rule s) (rush_rule s)).1
    (List.replicate x 1) e (u-1) R h hne (by
      rw [split_cost, ones_sum, List.length_replicate]
      omega)
  rw [List.length_replicate] at he
  change s.A (board x R) (u-1) ≤ x + e - 1 + s.B R 0 at he
  omega

theorem b_rush (s : Scores) (a : ℕ) (M : Parts) (hm : Bulk M) (len : 2 ≤ M.card) :
    s.B (board a M) 0 + 2 ≤ a + M.card := by
  have live : M ≠ 0 := Multiset.card_pos.mp (by omega)
  obtain ⟨u, L, rfl, top⟩ := greatest live
  have hu := hm u (Multiset.mem_cons_self _ _)
  have hl : Bulk L := fun t ht => hm t (Multiset.mem_cons_of_mem ht)
  have h := rush_rule s _ (u-1) (board_good a hl)
  rw [board_card] at h
  rw [Multiset.card_cons] at len
  rw [board_cons, right_size s (by omega) (board_good a hl)
    (Or.inl ⟨hu, board_top a u (by omega) top⟩), Multiset.card_cons]
  omega

theorem tall_sum (P : List ℕ) (h : ∀ r ∈ P, 4 ≤ r) : 4 * P.length ≤ P.sum := by
  induction P with
  | nil => exact le_rfl
  | cons r P ih =>
    have hr := h r (List.mem_cons_self ..)
    specialize ih (fun u hu => h u (List.mem_cons_of_mem r hu))
    rw [List.length_cons, List.sum_cons]
    omega

/-- Opening the prefix P is affordable whenever its total size fits
the singleton supply a and e pairs of inner moves. For a large budget
we can stop earlier and rush immediately. -/
theorem b_schedule (s : Scores) (a e : ℕ) (P S : List ℕ)
    (len : 2 ≤ S.length) (wide : ∀ r ∈ P, 4 ≤ r) (rest : ∀ r ∈ S, 3 ≤ r)
    (ord : (P ++ S).Pairwise (· ≥ ·)) (pay : P.sum ≤ a + 2*e) :
    s.B (board a ↑(P ++ S)) 0 + 2*P.length + 2 ≤ a + (P ++ S).length + e := by
  induction P generalizing a e with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero]
    have h := b_rush s a (S : Parts) (fun r hr => rest r (Multiset.mem_coe.mp hr)) len
    exact h.trans (Nat.le_add_right _ _)
  | cons u P ih =>
    have hu := wide u (List.mem_cons_self ..)
    have hw : ∀ r ∈ P, 4 ≤ r := fun r hr => wide r (List.mem_cons_of_mem _ hr)
    have hl : Bulk (↑(P ++ S) : Parts) := by
      intro r hr
      rcases List.mem_append.mp (Multiset.mem_coe.mp hr) with m | m
      · exact le_trans (by decide) (hw r m)
      · exact rest r m
    rw [List.cons_append, List.pairwise_cons] at ord
    rw [List.sum_cons] at pay
    rw [List.cons_append, List.length_cons, List.length_cons, ← Multiset.cons_coe, board_cons,
      right_size s (by omega) (board_good a hl)
        (Or.inl ⟨by omega, board_top a u (by omega)
          (fun t ht => ord.1 t (Multiset.mem_coe.mp ht))⟩)]
    have hc : (↑(P ++ S) : Parts).card = P.length + S.length := List.length_append
    by_cases large : 2 * (P.length + 1) ≤ e
    · have h := rush_rule s _ (u-1) (board_good a hl)
      rw [board_card, hc] at h
      rw [List.length_append]
      omega
    have hsum := tall_sum P hw
    let f := min 1 e
    let x := u - 2*f
    have hx : x + 2*f = u := by unfold x f; omega
    have xa : x ≤ a := by unfold x f; omega
    have fe : f ≤ e := min_le_right _ _
    have hi := ih (a-x) (e-f) hw ord.2 (by omega)
    have live : board (a-x) ↑(P ++ S) ≠ 0 := Multiset.card_pos.mp (by
      rw [board_card, hc]
      omega)
    have h := spend s u x f _ (board_good (a-x) hl) live (by omega) hx
    have eq : board x (board (a-x) ↑(P ++ S)) = board a ↑(P ++ S) := by
      simp only [board, ← add_assoc, ← Multiset.replicate_add, Nat.add_sub_of_le xa]
    rw [eq] at h
    omega

end TripleGame
