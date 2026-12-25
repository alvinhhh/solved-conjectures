import GossipMulti

namespace Gossip
namespace Calls

private theorem rtg_mono {V : Type} {r p : V → V → Prop} (h : ∀ x y, r x y → p x y)
    {u v : V} (hp : Relation.ReflTransGen r u v) : Relation.ReflTransGen p u v := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ _ hbc)

private theorem path_arcs {V A : Type} {E : Network V A} {L : Times V A}
    {s : List V} {n : ℕ} {u v : V} (h : Path E L s n u v) :
    ∃ R : Network V A, (∀ x y c, R x y c → E x y c ∧ n ≤ L x y c) ∧
      Relation.ReflTransGen (support R) u v ∧
      ∀ x y c, R x y c →
        Relation.ReflTransGen (support (fun p q d => E p q d ∧ L p q d < L x y c)) u x ∧
        Relation.ReflTransGen (support (fun p q d => E p q d ∧ L x y c ≤ L p q d)) x v := by
  induction h with
  | stop _ =>
    exact ⟨fun _ _ _ => False, fun _ _ _ h => False.elim h,
      Relation.ReflTransGen.refl, fun _ _ _ h => False.elim h⟩
  | @step s n a b z c hx hE hn ht ih =>
    obtain ⟨R, hR, hp, hs⟩ := ih
    refine ⟨fun x y d => (x = a ∧ y = b ∧ d = c) ∨ R x y d, ?_, ?_, ?_⟩
    · rintro x y d (⟨hx, hy, hd⟩ | h)
      · rw [hx, hy, hd]
        exact ⟨hE, hn⟩
      · exact ⟨(hR x y d h).1, by have := (hR x y d h).2; omega⟩
    · refine Relation.ReflTransGen.head ⟨c, Or.inl ⟨rfl, rfl, rfl⟩⟩ ?_
      exact rtg_mono (fun x y ⟨d, h⟩ => ⟨d, Or.inr h⟩) hp
    · rintro x y d (⟨hx, hy, hd⟩ | h)
      · rw [hx, hy, hd]
        refine ⟨Relation.ReflTransGen.refl,
          Relation.ReflTransGen.head ⟨c, hE, Nat.le_refl _⟩ ?_⟩
        exact rtg_mono
          (fun p q ⟨d, h⟩ => ⟨d, (hR p q d h).1,
            by have := (hR p q d h).2; omega⟩) hp
      · exact ⟨Relation.ReflTransGen.head
          ⟨c, hE, by have := (hR x y d h).2; omega⟩ (hs x y d h).1,
          (hs x y d h).2⟩

private theorem routing_pair {V A : Type} {E : Network V A} {a b r : V}
    {I O : Network V A}
    (hI : ∀ u v c, I u v c → E u v c) (hO : ∀ u v c, O u v c → E u v c)
    (hd : ∀ u v c, I u v c → O u v c → False)
    (ga : Relation.ReflTransGen (support I) a r)
    (gb : Relation.ReflTransGen (support I) b r)
    (sa : Relation.ReflTransGen (support O) r a)
    (sb : Relation.ReflTransGen (support O) r b) : Routing E {a, b} r I O := by
  refine ⟨hI, hO, hd, ?_, ?_⟩
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with h | h
    · rw [h]
      exact ga
    · rw [Set.mem_singleton_iff.mp h]
      exact gb
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with h | h
    · rw [h]
      exact sa
    · rw [Set.mem_singleton_iff.mp h]
      exact sb

theorem two_terminals {V A : Type} {E : Network V A} {L : Times V A} {a b : V}
    (h : Connects E L {a, b}) : Pivot E {a, b} := by
  have ma : a ∈ ({a, b} : Set V) := Set.mem_insert _ _
  have mb : b ∈ ({a, b} : Set V) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨R₁, hE₁, hp₁, hs₁⟩ := path_arcs (h a ma b mb)
  obtain ⟨R₂, hE₂, hp₂, hs₂⟩ := path_arcs (h b mb a ma)
  show ∃ r I O, Routing E {a, b} r I O
  by_cases hc : ∃ x y c, R₁ x y c ∧ R₂ x y c
  · obtain ⟨x, y, c, h₁, h₂⟩ := hc
    exact ⟨x, fun p q d => E p q d ∧ L p q d < L x y c,
      fun p q d => E p q d ∧ L x y c ≤ L p q d,
      routing_pair (fun _ _ _ hI => hI.1) (fun _ _ _ hO => hO.1)
        (fun _ _ _ hI hO => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hI.2 hO.2))
        (hs₁ x y c h₁).1 (hs₂ x y c h₂).1 (hs₂ x y c h₂).2 (hs₁ x y c h₁).2⟩
  · exact ⟨a, R₂, R₁,
      routing_pair (fun u v c hI => (hE₂ u v c hI).1)
        (fun u v c hO => (hE₁ u v c hO).1)
        (fun u v c hI hO => hc ⟨u, v, c, hO, hI⟩)
        Relation.ReflTransGen.refl hp₂ Relation.ReflTransGen.refl hp₁⟩

end Calls
end Gossip

#print axioms Gossip.Calls.two_terminals
