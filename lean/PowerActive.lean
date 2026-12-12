import PowerEnergy
import PowerBasic

noncomputable section
namespace RationalPower.Balance

private theorem active_zero (ps : List (ℕ × ℕ))
    (hp : ∀ z ∈ ps, 0 < z.1) : active ps 0 = 0 := by
  induction ps with
  | nil => simp [active, bill]
  | cons z ps ih =>
    have hz := hp z (List.mem_cons_self ..)
    have hn : ¬(z.1 ≤ 0 ∧ 0 < z.2) := by omega
    change (if z.1 ≤ 0 ∧ 0 < z.2 then (1 : ℝ) else 0) + active ps 0 = 0
    rw [ite_eq_right hn, zero_add]
    exact ih (fun w hw => hp w (List.mem_cons_of_mem _ hw))

private theorem isum_diff {a b : ℕ} (h : a ≤ b) (F : ℕ → ℝ) :
    isum a b (fun j => F (j + 1) - F j) = F b - F a := by
  induction b, h using Nat.le_induction with
  | base => simp [isum]
  | succ b hab ih =>
    have hs : isum a (b + 1) (fun j => F (j + 1) - F j) =
        isum a b (fun j => F (j + 1) - F j) + (F (b + 1) - F b) :=
      Finset.sum_Ico_succ_top hab _
    rw [hs, ih]
    ring

theorem active_total {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ)
    (ps : List (ℕ × ℕ)) (hp : ∀ z ∈ ps, 0 < z.1)
    (h : ∀ j ∈ Finset.Ico 1 (n + 1), active ps j ≤
      ((Fac w n (j + 1)).card : ℝ) - (Fac w n j).card + 1) :
    isum 0 (n + 1) (active ps) ≤ (n : ℝ) - (Fac w n 1).card := by
  have hfirst : isum 0 1 (active ps) = active ps 0 := by simp [isum]
  rw [isum_split (a := 0) (v := 1) (b := n + 1) (by omega) (by omega) (active ps),
    hfirst, active_zero ps hp, zero_add]
  have hend : (Fac w n (n + 1)).card = 0 := by simp [Fac]
  have hd : isum 1 (n + 1) (fun j =>
      ((Fac w n (j + 1)).card : ℝ) - (Fac w n j).card) =
      ((Fac w n (n + 1)).card : ℝ) - (Fac w n 1).card :=
    isum_diff (by omega) (fun j => ((Fac w n j).card : ℝ))
  have hone : isum 1 (n + 1) (fun _ => (1 : ℝ)) = (n : ℝ) := by simp [isum]
  calc
    isum 1 (n + 1) (active ps) ≤ isum 1 (n + 1) (fun j =>
        ((Fac w n (j + 1)).card : ℝ) - (Fac w n j).card + 1) := by
      apply Finset.sum_le_sum
      exact h
    _ = isum 1 (n + 1) (fun j =>
        ((Fac w n (j + 1)).card : ℝ) - (Fac w n j).card) +
        isum 1 (n + 1) (fun _ => (1 : ℝ)) := by
      simp only [isum, Finset.sum_add_distrib]
    _ = (n : ℝ) - (Fac w n 1).card := by rw [hd, hone, hend]; norm_num; ring

end RationalPower.Balance
end
