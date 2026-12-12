import PowerFib
import PowerSample

namespace RationalPower

theorem ones_block (w : Bits) (s d : ℕ) :
    ones w s d = (block w s d).count true := by
  induction d with
  | zero => simp [ones, block]
  | succ d ih =>
    unfold ones block at ih ⊢
    rw [Finset.sum_range_succ, List.ofFn_succ_last, List.count_append, ih]
    simp [List.count_singleton]

private theorem block_add (w : Bits) (s a b : ℕ) :
    block w s (a+b) = block w s a ++ block w (s+a) b := by
  unfold block
  rw [List.ofFn_add]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

private theorem split_block {w : Bits} {s l : ℕ} {A B : List Bool}
    (h : block w s l = A ++ B) :
    block w s A.length = A ∧ block w (s+A.length) B.length = B := by
  have hl := congrArg List.length h
  rw [block_length, List.length_append] at hl
  rw [hl, block_add] at h
  exact List.append_inj h (block_length _ _ _)

private theorem take_block {w : Bits} {s l d : ℕ} (hd : d ≤ l) :
    (block w s l).take d = block w s d := by
  rw [← Nat.add_sub_of_le hd, block_add]
  exact List.take_left' (block_length _ _ _)

theorem pair_patches {w : Bits} {n m K j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j)
    (hle : j+2 ≤ K) (hf : 2*p m K ≤ n)
    (hs : block w 0 (2*p m K) = fibWord m K ++ fibWord m K) :
    Patch w n (p m (j+1)) (p m j) (p m (j+1)-2) ∧
    Patch w n 0 (p m (j+1)) (p m j-2) := by
  let X := fibWord m j
  let Y := fibWord m (j+1)
  let x := p m j
  let y := p m (j+1)
  have hx : 2 ≤ x := by
    have hmono : StrictMono (p m) := strictMono_nat_of_lt_succ (increasing hm)
    have h₁ : 2 ≤ p m 1 := by rw [p_one hm]; exact hm
    exact h₁.trans (hmono.monotone hj)
  have hy : x < y := increasing hm j
  have hp := nested_square hm (by omega : 2 ≤ j+2) hle
  have hlen : 2*(y+x) ≤ n := by
    have h := hp.length_le
    rw [List.length_append, List.length_append] at h
    change p m (j+2) + p m (j+2) ≤ p m K + p m K at h
    rw [p_step] at h
    change 2*(p m (j+1) + p m j) ≤ n
    omega
  obtain ⟨R, hR⟩ := hp
  rw [← hR] at hs
  have sq : block w 0 ((Y ++ X) ++ (Y ++ X)).length = (Y ++ X) ++ (Y ++ X) :=
    (split_block hs).1
  obtain ⟨h₀, h₂⟩ := split_block sq
  rw [List.length_append] at h₀ h₂
  change block w 0 (y+x) = Y ++ X at h₀
  rw [Nat.zero_add] at h₂
  change block w (y+x) (y+x) = Y ++ X at h₂
  obtain ⟨hY, hX⟩ := split_block h₀
  rw [Nat.zero_add] at hX
  change block w y x = X at hX
  change block w 0 y = Y at hY
  have h₁ : block w y (x+y) = X ++ Y := by
    have hY' : block w (y+x) y = Y := (split_block h₂).1
    rw [block_add, hX, hY']
  have hc : (Y ++ X).take (x+y-2) = (X ++ Y).take (x+y-2) := almost_commute hm j
  have hleft := hc
  rw [← h₀, ← h₁, take_block (by omega), take_block (by omega)] at hleft
  rw [← h₂, ← h₁, take_block (by omega), take_block (by omega)] at hc
  change Patch w n y x (y-2) ∧ Patch w n 0 y (x-2)
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, ⟨by omega, by omega, ?_, ?_⟩⟩
  · intro i hi
    rw [Nat.add_right_comm y i x]
    exact (block_agree _ _ _ _ _).mp hc.symm i (by omega)
  · rw [ones_block, hX]
    exact primitive_count hm j
  · intro i hi
    rw [Nat.zero_add, Nat.add_comm i y]
    simpa only [Nat.zero_add] using (block_agree _ _ _ _ _).mp hleft i (by omega)
  · rw [ones_block, hY]
    exact primitive_count hm (j+1)

end RationalPower
