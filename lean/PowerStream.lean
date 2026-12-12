import PowerFib
import PowerSample

namespace RationalPower

private theorem double_block (w : Bits) (d : ℕ) (hw : ∀ i, w (i+d) = w i) :
    block w 0 (2*d) = block w 0 d ++ block w 0 d := by
  apply List.ext_getElem (by simp only [block_length, List.length_append]; omega)
  intro i _ _
  by_cases hi : i < d
  · rw [List.getElem_append_left (by rw [block_length]; exact hi)]
    simp [block]
  · have hd := Nat.le_of_not_gt hi
    rw [List.getElem_append_right (by rw [block_length]; exact hd)]
    have h := hw (i-d)
    rw [Nat.sub_add_cancel hd] at h
    simpa [block] using h

theorem repeated {m K n : ℕ} (hm : 2 ≤ m) (hf : 3*p m K ≤ n)
    (hcount : ∀ (w : Bits) (s d : ℕ), ones w s d = (block w s d).count true) :
    ∃ w : Bits, block w 0 (2*p m K) = fibWord m K ++ fibWord m K ∧
      Patch w n 0 (p m K) (n-2*p m K) := by
  let w : Bits := fun i => ((fibWord m K)[i % p m K]?).getD false
  have hw (i : ℕ) : w (i+p m K) = w i := by
    simp only [w, Nat.add_mod_right]
  have first : block w 0 (p m K) = fibWord m K := by
    apply List.ext_getElem (by simp [p])
    intro i _ hi
    have hmod : i % p m K = i := Nat.mod_eq_of_lt hi
    simp [block, w, hmod, List.getElem?_eq_getElem hi]
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [double_block w _ hw, first]
  · cases K with
    | zero => rw [p_zero]; omega
    | succ k => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (increasing hm k)
  · omega
  · exact fun i _ => (hw (0+i)).symm
  · rw [hcount, first]
    exact primitive_count hm K

end RationalPower
