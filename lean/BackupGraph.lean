import BackupBoard
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Every board graph is triangle-free, and it is connected when there are
at least two colours. -/
namespace Backup
namespace Board
open Node

variable {k : ℕ} {P L : Type}

/-- The possible neighbours of a line. -/
private def Beside (B : Board k P L) (a : L) : B.Node → Prop
  | .pt v => ∃ i, B.line v i = a
  | .ln b => B.cross a b
  | .hub => False
  | .mid _ => False
  | .post b => b = a
  | .arch f => f.val.1 = a ∨ f.val.2 = a
  | .guard c => B.sign c = false ∧ B.cross c a
  | .link f => f.val.2 = a

private theorem beside {B : Board k P L} {a : L} {z : B.Node}
    (h : B.graph.Adj (.ln a) z) : Beside B a z := by
  rcases h with h | h
  · cases h with
    | direct h => exact h
  · cases h with
    | inc v i => exact ⟨i, rfl⟩
    | postLine => exact rfl
    | archL f => exact Or.inl rfl
    | archR f => exact Or.inr rfl
    | direct h => exact B.flip h
    | cover ha h => exact ⟨ha, h⟩
    | linkLine f => exact rfl

/-- The two ends of a direct edge have no common neighbour. -/
private theorem apart {B : Board k P L} {a b : L} (h : B.cross a b) (z : B.Node)
    (ha : Beside B a z) (hb : Beside B b z) : False := by
  have hs := B.opposite h
  cases z with
  | pt v =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact hs (B.parallel v i j)
  | ln c =>
    have h1 := B.opposite (show B.cross a c from ha)
    have h2 := B.opposite (show B.cross b c from hb)
    revert hs h1 h2
    cases B.sign a <;> cases B.sign b <;> cases B.sign c <;> simp
  | hub => exact ha
  | mid e => exact ha
  | post c => exact hs (congrArg B.sign ((show c = a from ha).symm.trans hb))
  | arch f =>
    have hn := f.property.2
    rcases ha with rfl | rfl <;> rcases hb with hb | hb
    · exact hs (congrArg B.sign hb)
    · exact hn (hb.symm ▸ h)
    · exact hn (hb.symm ▸ B.flip h)
    · exact hs (congrArg B.sign hb)
  | guard c =>
    have h1 := B.opposite ha.2
    have h2 := B.opposite hb.2
    have hc : B.sign c = false := ha.1
    revert hs h1 h2 hc
    cases B.sign a <;> cases B.sign b <;> cases B.sign c <;> simp
  | link f => exact hs (congrArg B.sign ((show f.val.2 = a from ha).symm.trans hb))

/-- An edge between two neighbours of a line cannot occur. -/
private theorem split {B : Board k P L} {a : L} {x z : B.Node}
    (hx : Beside B a x) (hz : Beside B a z) (h : B.Edge x z) : False := by
  cases h with
  | inc v i => exact apart (B.flip hz) (.pt v) ⟨i, rfl⟩ hx
  | roadL e => exact hx
  | roadR e => exact hx
  | postHub b => exact hz
  | postLine b => exact apart (B.flip hz) (.post b) rfl hx
  | archL f => exact apart (B.flip hz) (.arch f) (Or.inl rfl) hx
  | archR f => exact apart (B.flip hz) (.arch f) (Or.inr rfl) hx
  | direct h => exact apart h (.ln a) (B.flip hx) (B.flip hz)
  | watch b => exact hz
  | cover hb h => exact apart (B.flip hz) (.guard _) ⟨hb, h⟩ hx
  | linkGuard f =>
    have e : f.val.2 = a := hx
    exact f.property.2 (e.symm ▸ hz.2)
  | linkLine f => exact apart (B.flip hz) (.link f) rfl hx

private theorem corner {B : Board k P L} {a : L} {x z : B.Node}
    (hx : B.graph.Adj (.ln a) x) (hz : B.graph.Adj (.ln a) z) : ¬ B.graph.Adj x z :=
  fun h => h.elim (split (beside hx) (beside hz)) (split (beside hz) (beside hx))

/-- Away from the lines, this is a proper two-colouring. -/
private def side (B : Board k P L) : B.Node → Bool
  | .pt _ => true
  | .hub => true
  | .link _ => true
  | _ => false

private theorem change {B : Board k P L} {x y : B.Node} (h : B.graph.Adj x y) :
    (∃ a, x = .ln a) ∨ (∃ a, y = .ln a) ∨ side B x ≠ side B y := by
  rcases h with h | h <;> cases h <;> simp [side]

theorem triangle_free {k : ℕ} {P L : Type} (B : Board k P L) :
    ∀ x y z : B.Node, B.graph.Adj x y → B.graph.Adj y z → ¬ B.graph.Adj z x := by
  intro x y z hxy hyz hzx
  rcases change hxy with ⟨a, rfl⟩ | ⟨a, rfl⟩ | h1
  · exact corner hxy hzx.symm hyz
  · exact corner hxy.symm hyz hzx.symm
  rcases change hyz with ⟨a, rfl⟩ | ⟨a, rfl⟩ | h2
  · exact corner hxy.symm hyz hzx.symm
  · exact corner hyz.symm hzx hxy.symm
  rcases change hzx with ⟨a, rfl⟩ | ⟨a, rfl⟩ | h3
  · exact corner hyz.symm hzx hxy.symm
  · exact corner hxy hzx.symm hyz
  revert h1 h2 h3
  cases side B x <;> cases side B y <;> cases side B z <;> simp

theorem joined {k : ℕ} {P L : Type} (B : Board k P L) (hk : 2 ≤ k) :
    B.graph.Connected := by
  have line (a : L) : B.graph.Reachable (.ln a) .hub :=
    (Edge.postLine a).adj.symm.reachable.trans (Edge.postHub a).adj.reachable
  have point (v : P) : B.graph.Reachable (.pt v) .hub :=
    (Edge.inc v ⟨0, by omega⟩).adj.reachable.trans (line _)
  have guard (a : L) : B.graph.Reachable (.guard a) .hub := (Edge.watch a).adj.reachable
  have all (x : B.Node) : B.graph.Reachable x .hub := by
    cases x with
    | pt v => exact point v
    | ln a => exact line a
    | hub => exact SimpleGraph.Reachable.refl _
    | mid e => exact (Edge.roadL e).adj.reachable.trans (point _)
    | post a => exact (Edge.postHub a).adj.reachable
    | arch f => exact (Edge.archL f).adj.reachable.trans (line _)
    | guard a => exact guard a
    | link f => exact (Edge.linkGuard f).adj.reachable.trans (guard _)
  exact { preconnected := fun x y => (all x).trans (all y).symm, nonempty := ⟨.hub⟩ }

end Board
end Backup

#print axioms Backup.Board.triangle_free
#print axioms Backup.Board.joined
