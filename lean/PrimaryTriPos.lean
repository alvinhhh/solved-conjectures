import PrimaryTri

/-! On three points the fixed-point counts of the first two powers
classify a map up to relabeling, except for chains and constants. -/

namespace PrimaryTrans
namespace TriPos

open Tri

private def total (f : Tri → Nat) : Nat := f a + f b + f c

private def hit (i j : Tri) : Nat := if i = j then 1 else 0

private def fixed (f : Tri → Tri) : Nat := total fun i => hit (f i) i

private theorem transpose (m : Tri → Tri → Nat) :
    total (fun i => total (m i)) = total (fun j => total fun i => m i j) := by
  simp only [total, Nat.add_left_comm, Nat.add_comm]

private theorem count_pairs (u v : Tri → Tri) :
    fixed (u ⋆ₚ v) = total (fun i => total fun j => hit (u i) j * hit (v j) i) := by
  unfold fixed mul
  apply congrArg total
  funext i
  generalize u i = k
  cases k <;> simp [total, hit]

private theorem reverse_count (u v : Tri → Tri) :
    fixed (u ⋆ₚ v) = fixed (v ⋆ₚ u) := by
  rw [count_pairs, count_pairs, transpose (fun i j => hit (u i) j * hit (v j) i)]
  apply congrArg total
  funext i
  apply congrArg total
  funext j
  exact Nat.mul_comm _ _

variable {G : Family Tri} {t x y z r s : Tri → Tri}

private theorem invariant (e : Edge G t x y) :
    fixed x = fixed y ∧ fixed (x ⋆ₚ x) = fixed (y ⋆ₚ y) := by
  obtain ⟨u, v, _, _, rfl, rfl⟩ := e
  exact ⟨reverse_count u v, reverse_count (u ⋆ₚ v ⋆ₚ u) v⟩

private def abc : Reindex Tri Tri :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

private def acb : Reindex Tri Tri :=
  ⟨tab a c b, tab a c b, by intro i; cases i <;> rfl, by intro i; cases i <;> rfl⟩

private def bac : Reindex Tri Tri :=
  ⟨tab b a c, tab b a c, by intro i; cases i <;> rfl, by intro i; cases i <;> rfl⟩

private def cba : Reindex Tri Tri :=
  ⟨tab c b a, tab c b a, by intro i; cases i <;> rfl, by intro i; cases i <;> rfl⟩

private def bca : Reindex Tri Tri :=
  ⟨tab b c a, tab c a b, by intro i; cases i <;> rfl, by intro i; cases i <;> rfl⟩

private def cab : Reindex Tri Tri :=
  ⟨bca.invFun, bca.toFun, bca.right, bca.left⟩

private def Relabel (x r : Tri → Tri) : Prop :=
  ∃ p : Reindex Tri Tri, ∀ i, x (p.toFun i) = p.toFun (r i)

private inductive Model : Nat → Nat → (Tri → Tri) → Prop
  | ident : Model 3 3 (tab a b c)
  | swap : Model 1 3 (tab b a c)
  | cycle : Model 0 0 (tab b c a)
  | retract : Model 2 2 (tab a b b)
  | tail : Model 0 2 (tab b a a)
  | constant : Model 1 1 (tab a a a)
  | chain : Model 1 1 (tab a a b)

private theorem classify (f : Tri → Tri) :
    ∃ r, Model (fixed f) (fixed (f ⋆ₚ f)) r ∧ Relabel f r := by
  rw [← tab_eta f]
  generalize f a = i
  generalize f b = j
  generalize f c = k
  cases i <;> cases j <;> cases k
  · exact ⟨_, Model.constant, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.chain, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.retract, cab, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.retract, bac, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.retract, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.ident, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.chain, acb, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.swap, bca, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.retract, acb, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.tail, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.tail, bac, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.swap, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.chain, bac, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.constant, bac, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.retract, cba, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.cycle, abc, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.tail, bca, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.chain, cba, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.tail, acb, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.cycle, acb, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.chain, cab, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.swap, acb, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.chain, bca, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.retract, bca, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.tail, cab, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.tail, cba, by intro i; cases i <;> rfl⟩
  · exact ⟨_, Model.constant, cab, by intro i; cases i <;> rfl⟩

private theorem forward (h : Full G) (p : Reindex Tri Tri) : Word G t p.toFun :=
  .perm (h _ p.invFun ⟨p.left, p.right⟩)

private theorem backward (h : Full G) (p : Reindex Tri Tri) : Word G t p.invFun :=
  .perm (h _ p.toFun ⟨p.right, p.left⟩)

private theorem model_word (h : Full G) (hx : Relabel x r) (w : Word G t x) :
    Word G t r := by
  obtain ⟨p, hp⟩ := hx
  have eq : p.toFun ⋆ₚ x ⋆ₚ p.invFun = r := by
    funext i
    exact (congrArg p.invFun (hp i)).trans (p.left (r i))
  rw [← eq]
  exact ((forward h p).append w).append (backward h p)

/-- Conjugate only the first product by changing the outer factors. -/
private theorem transport (h : Full G) (hx : Relabel x r) (e : Edge G t r y) :
    Edge G t x y := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨u, v, wu, wv, rfl, rfl⟩ := e
  refine ⟨p.invFun ⋆ₚ u, v ⋆ₚ p.toFun, (backward h p).append wu,
    wv.append (forward h p), ?_, ?_⟩
  · funext i
    exact (hp (p.invFun i)).symm.trans (congrArg x (p.right i))
  · funext i
    exact congrArg u (p.left (v i))

private theorem diagonal (h : Full G) (w : Word G t r) : Edge G t r r :=
  ⟨r, id, w, forward h abc, rfl, rfl⟩

/-- Precomposing 001 by the swap of b and c gives 010. -/
private theorem chain_edge (h : Full G) (w : Word G t (tab a a b)) :
    Edge G t (tab a a b) (tab a a a) := by
  refine ⟨tab a a b, acb.toFun ⋆ₚ tab a a b, w, (forward h acb).append w, ?_, ?_⟩
  all_goals funext i; cases i <;> rfl

private theorem model_edge (h : Full G) {i j : Nat} (mr : Model i j r) (ms : Model i j s)
    (wr : Word G t r) (ws : Word G t s) : Edge G t r s := by
  cases mr <;> cases ms
  all_goals first
    | exact diagonal h wr
    | exact chain_edge h wr
    | exact (chain_edge h ws).flip

private theorem join (h : Full G) (wx : Word G t x) (wz : Word G t z)
    (e : fixed x = fixed z) (e₂ : fixed (x ⋆ₚ x) = fixed (z ⋆ₚ z)) : Edge G t x z := by
  obtain ⟨r, mr, hx⟩ := classify x
  obtain ⟨s, ms, hz⟩ := classify z
  rw [e, e₂] at mr
  have rs := model_edge h mr ms (model_word h hx wx) (model_word h hz wz)
  exact transport h hx (transport h hz rs.flip).flip

end TriPos

theorem tri_full_good {G : Family Tri} (h : Full G) : Good G := by
  intro t x y z xy yz
  obtain ⟨e, e₂⟩ := TriPos.invariant xy
  obtain ⟨d, d₂⟩ := TriPos.invariant yz
  exact TriPos.join h xy.member yz.flip.member (e.trans d) (e₂.trans d₂)

end PrimaryTrans
