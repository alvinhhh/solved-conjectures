import SingletonPack

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
  {C : α → Option (Fin (k+1)) → ℝ} {q : ℝ}

theorem homogeneous (h : Design C q) {t t' : ℝ} {y y' : α → ℝ}
    {x x' : Fin (k+1) → ℝ} (hs : System C t y x 1)
    (hz : Vanishes (pack t y x) (pack t' y' x')) :
    System C t' y' x' 0 := by
  obtain ⟨hy, ht, hx, hj⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    have hu := test_pack hz 0 (fun l => if l = i then 1 else 0)
      (fun j => C i (some j)) (Or.inl rfl)
      (fun l => by split <;> simp) (fun j => h.1 i (some j))
    simp [probe, ite_mul] at hu
    apply eq_neg_of_add_eq_zero_left
    apply hu
    left
    rw [hy]
    simp [sweep]
  · have hu := test_pack hz 1 (fun i => C i none) (fun _ => 0) (Or.inr rfl)
      (fun i => h.1 i none) (fun _ => Or.inl rfl)
    simp [probe] at hu
    exact hu (Or.inl ht)
  · have hu := test_pack hz 0 (fun _ => 0) (fun l => if l = 0 then 1 else 0)
      (Or.inl rfl) (fun _ => Or.inl rfl) (fun l => by split <;> simp)
    simp [probe, ite_mul, hx] at hu
    exact hu
  · intro j
    have hu := test_pack hz 1 (fun i => C i (some j.castSucc))
      (fun l => if l = j.succ then 1 else 0) (Or.inr rfl)
      (fun i => h.1 i _) (fun l => by split <;> simp)
    simp [probe, ite_mul] at hu
    have ha := hj j
    unfold total at ha ⊢
    have hb := hu (Or.inl (by linarith only [ha]))
    linarith only [hb]

theorem force_chain (h : Design C q) {t : ℝ} {y : α → ℝ} {x : Fin (k+1) → ℝ}
    (hs : System C t y x 1) : Pins (extend (pack t y x) (-1)) none := by
  apply vanishes_pins
  intro z hz
  let y' (i : α) := z (some (.inl i))
  let x' (j : Fin (k+1)) := z (some (.inr j))
  have he : z = pack (z none) y' x' := by funext i; rcases i with (_ | (_ | _)) <;> rfl
  rw [he] at hz
  obtain ⟨ht, hy, hx⟩ := system_zero h (homogeneous h hs hz)
  rintro (_ | (i | j))
  · exact ht
  · exact hy i
  · exact hx j

#print axioms homogeneous
#print axioms force_chain
end SingletonRatio
