import LastLengths
import LastSpread

namespace LastGap

/-- A positive coefficient at each residue allows any further multiple of a
to be added without changing the support. -/
theorem tail {W s a M j : Nat} {w : List Nat} (hW : W = M+a) (ha : 0 < a)
    (hf : W ≤ a * 2^s)
    (hb : ∀ y, y < W → ((row (rows W s w) j).testBit y = true ↔ Has w y j))
    (h : (takePos W s a (row (rows W s w) j) >>> M) = mask a) :
    ∀ x ≥ M, Has (a::w) x (j+1) := by
  intro x hx
  let r := (x-M) % a
  have hr : r < a := Nat.mod_lt _ ha
  have hw : M + r < W := by omega
  have bit : (takePos W s a (row (rows W s w) j)).testBit (M+r) = true := by
    rw [← Nat.testBit_shiftRight, h]
    simp [mask, Nat.shiftLeft_eq, hr]
  obtain ⟨y, t, hy, he⟩ := (takePos_bit hw hf).mp bit
  have hbase := (hb y (by omega)).mp hy
  apply (has_cons a w x (j+1)).mpr
  refine Or.inr ⟨y, (x-M)/a + t, j, hbase, ?_, rfl⟩
  have hd : r + a * ((x-M)/a) = x-M := Nat.mod_add_div _ _
  rw [Nat.add_assoc, Nat.mul_add]
  omega

end LastGap
