import CombReduce

/-! The comb-word model for A347855 and independent rotations of n positions. -/
namespace CombModel

theorem comb_product (n : ℕ) :
    Fintype.card (Objects n) * (2*n).factorial = 3^n * (slots n n).prod := by
  let d := (2*n).factorial
  let b := (slots n n).prod
  have he : tokens n + d.factorization 3 = n + b.factorization 3 := by
    have hb := budget n
    unfold tokens
    dsimp [d, b]
    omega
  rw [objects_card]
  calc
    3 ^ tokens n * (bases n).prod * d =
        3 ^ tokens n * (bases n).prod * (3 ^ d.factorization 3 * ordCompl[3] d) :=
      congrArg (fun x => 3 ^ tokens n * (bases n).prod * x)
        (Nat.ordProj_mul_ordCompl_eq_self d 3).symm
    _ = 3 ^ (tokens n + d.factorization 3) * ((bases n).prod * ordCompl[3] d) := by
      rw [pow_add]
      ac_rfl
    _ = 3 ^ (n + b.factorization 3) * ordCompl[3] b := by
      rw [he, quotient_size]
    _ = 3 ^ n * b := by
      rw [pow_add, mul_assoc]
      exact congrArg (fun x => 3^n * x) (Nat.ordProj_mul_ordCompl_eq_self b 3)

/-- The cardinality of the model, with the denominator in (30) cleared. -/
theorem model_card (n : ℕ) :
    Fintype.card (Objects n) * (2*n).factorial * (forced n n).prod * n.factorial =
      3^n * (4*n).factorial := by
  have h := slots_product n n
  rw [show n + 3*n = 4*n by omega] at h
  rw [comb_product, ← h]
  ac_rfl

/-- Place the given shifts at the first n ternary positions. -/
def extend {n : ℕ} (_hn : ¬ 3 ∣ n) (g : Colors n) : Colors (tokens n) :=
  fun i => if h : i.val < n then g ⟨i.val,h⟩ else 0

theorem extend_zero {n : ℕ} (hn : ¬ 3 ∣ n) : extend hn 0 = 0 := by
  funext i
  simp [extend]

theorem extend_add {n : ℕ} (hn : ¬ 3 ∣ n) (g h : Colors n) :
    extend hn (g + h) = extend hn g + extend hn h := by
  funext i
  by_cases hi : i.val < n <;> simp [extend, hi]

theorem extend_inj {n : ℕ} (hn : ¬ 3 ∣ n) (g : Colors n) (he : extend hn g = 0) :
    g = 0 := by
  funext j
  have hj := congrFun he ⟨j.val,lt_of_lt_of_le j.isLt (tokens_enough hn)⟩
  simpa [extend, j.isLt] using hj

def act {n : ℕ} (hn : ¬ 3 ∣ n) (g : Colors n) (w : Objects n) : Objects n :=
  rotate (extend hn g) w

theorem act_zero {n : ℕ} (hn : ¬ 3 ∣ n) (w : Objects n) : act hn 0 w = w := by
  rw [act, extend_zero, rotate_zero]

theorem act_add {n : ℕ} (hn : ¬ 3 ∣ n) (g h : Colors n) (w : Objects n) :
    act hn (g+h) w = act hn g (act hn h w) := by
  unfold act
  rw [extend_add, rotate_add]

theorem act_free {n : ℕ} (hn : ¬ 3 ∣ n) (g : Colors n) (w : Objects n)
    (hw : act hn g w = w) : g = 0 :=
  extend_inj hn g (rotate_free (extend hn g) w hw)

theorem alternative_model (n : ℕ) :
    Fintype.card (Objects n) * (2*n).factorial * (forced n n).prod * n.factorial =
      3^n * (4*n).factorial ∧
    Fintype.card (Objects n) = 3^tokens n * (bases n).prod ∧
    ¬ 3 ∣ (bases n).prod ∧
    (∀ hn : ¬ 3 ∣ n, n ≤ tokens n ∧
      (∀ w, act hn 0 w = w) ∧
      (∀ g h w, act hn (g+h) w = act hn g (act hn h w)) ∧
      (∀ g w, act hn g w = w → g = 0) ∧
      Fintype.card (Colors n) = 3^n ∧ 3^n ∣ Fintype.card (Objects n)) := by
  refine ⟨model_card n, objects_card n, uncoloured_coprime n, fun hn =>
    ⟨tokens_enough hn, act_zero hn, act_add hn, act_free hn, colors_card n, ?_⟩⟩
  refine ⟨3^(tokens n-n) * (bases n).prod, ?_⟩
  rw [objects_card, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (tokens_enough hn)]

end CombModel

#print axioms CombModel.comb_product
#print axioms CombModel.model_card
#print axioms CombModel.extend
#print axioms CombModel.extend_zero
#print axioms CombModel.extend_add
#print axioms CombModel.extend_inj
#print axioms CombModel.act
#print axioms CombModel.act_zero
#print axioms CombModel.act_add
#print axioms CombModel.act_free
#print axioms CombModel.alternative_model
