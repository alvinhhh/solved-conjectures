import SignatureModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace LifeSignature

private theorem pack_injective : Function.Injective pack := by
  intro m n h
  simp only [pack, Prod.mk.injEq] at h
  have index : ∀ i : Idx, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  funext i
  rcases index i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h.1, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

private theorem pack_surjective : Function.Surjective pack := by
  rintro ⟨a,b,c,d,e,f⟩
  exact ⟨fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | _ => f, rfl⟩

private theorem up_pack (m : Mask) : up (pack m) = size m := by
  have allIdx : (Finset.univ : Finset Idx) = {0,1,2,3,4,5} := by decide
  have add (i : Idx) (s : Finset Idx) (hi : i ∉ s) :
      ((insert i s).filter (fun j => m j = true)).card =
        (m i).toNat + (s.filter (fun j => m j = true)).card := by
    cases h : m i <;> simp [Finset.filter_insert, h, hi, Nat.add_comm]
  have last : (({5} : Finset Idx).filter (fun j => m j = true)).card = (m 5).toNat := by
    simpa using add 5 ∅ (by simp)
  simp [size, allIdx, add, last, up, pack, Nat.add_assoc]

private theorem count_states (p : State → Bool) :
    (Finset.univ.filter (fun m : Mask => p (pack m) = true)).card =
      (states.filter p).length := by
  rw [← List.toFinset_card_of_nodup (once.filter p)]
  refine Finset.card_bij (fun m _ => pack m) ?_ ?_ ?_
  · intro m hm
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨exhaustive _, (Finset.mem_filter.mp hm).2⟩)
  · intro m _ n _ h
    exact pack_injective h
  · intro s hs
    obtain ⟨m, rfl⟩ := pack_surjective s
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (List.mem_filter.mp (List.mem_toFinset.mp hs)).2⟩, rfl⟩

theorem mask_count {k : ℕ} (hk : k ≤ 6) :
    (Finset.univ.filter (fun m : Mask => size m = 6-k)).card *
      k.factorial * (6-k).factorial = 720 := by
  have hc := count_states (fun s => up s == 6-k)
  simp only [beq_iff_eq, up_pack] at hc
  rw [hc]
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem alive_count (w : System) (k : ℕ) :
    (Finset.univ.filter (fun m : Mask => size m = 6-k ∧ w (pack m) = true)).card *
      k.factorial * (6-k).factorial = alive w k := by
  have hc := count_states (fun s => (up s == 6-k) && w s)
  simp only [Bool.and_eq_true, beq_iff_eq, up_pack] at hc
  rw [hc, alive]

private theorem change_mono {w : System} (hw : coherent w = true)
    (s : State) (n : ℕ) (hn : n < 6) {a b : Bool} (hab : a = true → b = true) :
    w (change s n a) = true → w (change s n b) = true := by
  simp only [coherent, Bool.and_eq_true, List.all_eq_true] at hw
  have h := (hw.2 n (List.mem_range.mpr hn)).1 s (exhaustive s)
  cases a <;> cases b
  · exact id
  · intro ha
    simpa [ha] using h
  · exact (Bool.false_ne_true (hab rfl)).elim
  · exact id

theorem live_nested {w : System} (hw : coherent w = true) {i j : ℕ} (h : i ≤ j) :
    live w j ⊆ live w i := by
  intro x hx
  let a := remaining x j
  let b := remaining x i
  have step (r : Idx) : a r = true → b r = true := by
    simp only [a, b, remaining, decide_eq_true_eq]
    exact Nat.le_trans h
  apply change_mono hw (b 0,b 1,b 2,b 3,b 4,a 5) 5 (by decide) (step 5)
  apply change_mono hw (b 0,b 1,b 2,b 3,a 4,a 5) 4 (by decide) (step 4)
  apply change_mono hw (b 0,b 1,b 2,a 3,a 4,a 5) 3 (by decide) (step 3)
  apply change_mono hw (b 0,b 1,a 2,a 3,a 4,a 5) 2 (by decide) (step 2)
  apply change_mono hw (b 0,a 1,a 2,a 3,a 4,a 5) 1 (by decide) (step 1)
  exact change_mono hw (a 0,a 1,a 2,a 3,a 4,a 5) 0 (by decide) (step 0) hx

#print axioms mask_count
#print axioms alive_count
#print axioms live_nested

end LifeSignature
