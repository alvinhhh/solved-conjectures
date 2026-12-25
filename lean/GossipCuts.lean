import GossipGraph

/-! Reachability cuts for the gathering and broadcasting arc sets. -/
namespace Gossip
open Node Relation

variable {k : ℕ} {r : Node k} {I O : Arcs (Node k)}

private theorem forward {V : Type} {R : Arcs V} {u v : V} (h : ReflTransGen R u v)
    (S : V → Prop) (h0 : S u) (closed : ∀ a b, R a b → S a → S b) : S v := by
  induction h with
  | refl => exact h0
  | tail _ step ih => exact closed _ _ step ih

private theorem backward {V : Type} {R : Arcs V} {u v : V} (h : ReflTransGen R u v)
    (S : V → Prop) (closed : ∀ a b, R a b → S b → S a) : S v → S u := by
  induction h with
  | refl => exact id
  | tail _ step ih => exact fun h => ih (closed _ _ step h)

/-- A non-root terminal's unique incoming arc is reserved for broadcasting. -/
theorem reserved (h : Routing graph (terminals k) r I O) (i : Fin k)
    (hi : r ≠ terminal i) : ¬I (gate i) (terminal i) := by
  intro e
  have out := h.spread (terminal i) ⟨i,rfl⟩
  suffices terminal i ≠ terminal i from this rfl
  apply forward out (fun u => u ≠ terminal i) hi
  rintro a _ ho _ rfl
  have hg := h.outward _ _ ho
  cases a <;> simp only [graph] at hg
  subst i
  exact h.separate _ _ e ho

private def sources (p : Pair k) : Node k → Prop
  | terminal j => incident j p
  | entry q | exit q => q = p
  | gate _ => False

/-- If the root is neither a terminal nor a gate, then at most two
terminals can get to it without using a reserved arc. -/
theorem off_pair (h : Routing graph (terminals k) r I O)
    (p : Pair k) (hr : r = entry p ∨ r = exit p) (i : Fin k) : incident i p := by
  have nr (j : Fin k) : r ≠ terminal j := by rcases hr with rfl | rfl <;> simp
  have h0 : sources p r := by rcases hr with rfl | rfl <;> rfl
  apply backward (h.gather (terminal i) ⟨i,rfl⟩) (sources p) _ h0
  intro a b e hb
  have arc := h.inward _ _ e
  cases a <;> cases b <;> simp only [graph, sources] at arc hb ⊢
  · subst_vars
    exact arc
  · exact arc.trans hb
  · subst_vars
    exact (reserved h _ (nr _) e).elim

/-- A backwards cut that contains terminal i and gate i and excludes
terminal j. Its only possible unreserved entering arc is the pair arc. -/
private def cut (i j : Fin k) : Node k → Prop
  | terminal t => t ≠ j
  | entry p => ¬incident j p
  | exit p => incident i p
  | gate t => t = i

theorem forced_pair (h : Routing graph (terminals k) r I O)
    {i : Fin k} (hr : r = terminal i ∨ r = gate i)
    (p : Pair k) (hp : incident i p) : I (entry p) (exit p) := by
  obtain ⟨j,ne,hj⟩ := other hp
  have h0 : cut i j r := by
    rcases hr with rfl | rfl
    · exact ne
    · rfl
  by_contra no
  suffices cut i j (terminal j) from this rfl
  apply backward (h.gather (terminal j) ⟨j,rfl⟩) (cut i j) _ h0
  intro a b e hb
  have arc := h.inward _ _ e
  cases a <;> cases b <;> simp only [graph, cut] at arc hb ⊢
  · rintro rfl
    exact hb arc
  · intro hj'
    subst_vars
    have he := unique_pair ne hb hj' hp hj
    subst p
    exact no e
  · subst_vars
    exact arc
  · subst_vars
    by_contra hne
    apply reserved h _ _ e
    rcases hr with rfl | rfl
    · exact fun h => hne (terminal.inj h).symm
    · simp

private def locked (i : Fin k) : Node k → Prop
  | terminal j | gate j => j = i
  | entry p => incident i p
  | exit _ => False

theorem blocked (h : Routing graph (terminals k) r I O)
    {i : Fin k} (hr : r = terminal i ∨ r = gate i) (j : Fin k) : j = i := by
  have h0 : locked i r := by rcases hr with rfl | rfl <;> rfl
  apply forward (h.spread (terminal j) ⟨j,rfl⟩) (locked i) h0
  intro a b e ha
  have arc := h.outward _ _ e
  cases a <;> cases b <;> simp only [graph, locked] at arc ha ⊢
  · subst_vars
    exact arc
  · subst_vars
    exact h.separate _ _ (forced_pair h hr _ ha) e
  · exact arc.symm.trans ha

end Gossip

#print axioms Gossip.reserved
#print axioms Gossip.off_pair
#print axioms Gossip.forced_pair
#print axioms Gossip.blocked
