import GossipMulti

/-! A simple path exists exactly when the source's secret reaches the target. -/
namespace Gossip
namespace Calls

variable {V A : Type} {E : Network V A} {L : Times V A}

private theorem Knows.mono {s v : V} {m n : ℕ} (h : Knows E L s v m)
    (hmn : m ≤ n) : Knows E L s v n := by
  cases h with
  | initial => exact .initial n
  | accept hE hL hk => exact .accept hE (Nat.lt_of_lt_of_le hL hmn) hk

private theorem Path.knows {S : List V} {n : ℕ} {a z s : V}
    (h : Path E L S n a z) (hs : Knows E L s a n) : ∃ m, Knows E L s z m := by
  induction h with
  | stop _ => exact ⟨_, hs⟩
  | step _ hE hn _ ih => exact ih (.accept hE (Nat.lt_succ_self _) (hs.mono hn))

/-- Fewer forbidden vertices and an earlier start keep a path valid. -/
private theorem Path.weaken {S : List V} {n : ℕ} {a z : V}
    (h : Path E L S n a z) : ∀ {S' : List V} {n' : ℕ},
    (∀ x ∈ S', x ∈ S) → n' ≤ n → Path E L S' n' a z := by
  induction h with
  | stop ha => exact fun hS _ => .stop fun h => ha (hS _ h)
  | step ha hE hn _ ih =>
    intro S' n' hS hn'
    refine .step (fun h => ha (hS _ h)) hE (Nat.le_trans hn' hn) (ih ?_ (Nat.le_refl _))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hS _ hx)

/-- A path either avoids a given vertex or has a suffix starting there. -/
private theorem Path.avoid {S : List V} {n : ℕ} {a z : V}
    (h : Path E L S n a z) (c : V) :
    Path E L (c :: S) n a z ∨ Path E L S n c z := by
  have fresh : ∀ {T : List V} {b : V}, b ∉ T → c ≠ b → b ∉ c :: T := by
    intro T b hb hc hm
    rcases List.mem_cons.mp hm with hm | hm
    · exact hc hm.symm
    · exact hb hm
  induction h with
  | @stop T m a ha =>
    by_cases hc : c = a
    · subst hc; exact .inr (.stop ha)
    · exact .inl (.stop (fresh ha hc))
  | @step T m a b z _ ha hE hn hp ih =>
    by_cases hc : c = a
    · subst hc; exact .inr (.step ha hE hn hp)
    · rcases ih with h | h
      · refine .inl (.step (fresh ha hc) hE hn (h.weaken ?_ (Nat.le_refl _)))
        intro x hx
        simp only [List.mem_cons] at hx ⊢
        exact or_left_comm.mp hx
      · exact .inr (h.weaken (fun _ hx => List.mem_cons_of_mem _ hx)
          (Nat.le_trans hn (Nat.le_succ _)))

private theorem Knows.path {s v t : V} {n : ℕ} (h : Knows E L s v n)
    (hp : Path E L [] n v t) : Path E L [] 0 s t := by
  induction h with
  | initial n => exact hp.weaken (fun _ hx => hx) (Nat.zero_le _)
  | @accept u v n _ hE hL _ ih =>
    apply ih
    rcases hp.avoid u with h | h
    · exact .step List.not_mem_nil hE (Nat.le_refl _) (h.weaken (fun _ hx => hx) hL)
    · exact h.weaken (fun _ hx => hx) (Nat.le_of_lt hL)

theorem paths_iff {V A : Type} {E : Network V A} {L : Times V A} {s t : V} :
    Path E L [] 0 s t ↔ ∃ n, Knows E L s t n :=
  ⟨fun h => h.knows (.initial 0), fun ⟨_, h⟩ => h.path (.stop List.not_mem_nil)⟩

end Calls
end Gossip

#print axioms Gossip.Calls.paths_iff
