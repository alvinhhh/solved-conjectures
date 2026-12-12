import LineTape

namespace KuhnLine.Codec
open Code

theorem flags_length {k : ℕ} (f : Fin k → Bool) : ((flag.vec k).put f).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (_ :: (flag.vec k).put (Fin.tail f)).length = _
    rw [List.length_cons,ih]

def natural : Codec ℕ :=
  (count.dep (F:=fun k => Fin k → Bool) flag.vec).map
    (fun x => pack x.2)
    (fun a => ⟨bits a,fun i => a.testBit i.val⟩)
    (fun _ => pack_digits Nat.lt_log2_self)

def signedValue (v : Bool × ℕ) : ℤ :=
  if v.1 then -(v.2 : ℤ) else v.2

def signed : Codec ℤ :=
  (flag.pair natural).map signedValue (fun a => (decide (a < 0),a.natAbs)) (by
    intro a
    simp only [signedValue,decide_eq_true_eq]
    split <;> omega)

def fraction : Codec ℚ :=
  (signed.pair natural).map (fun v => Rat.divInt v.1 v.2)
    (fun q => (q.num,q.den)) Rat.num_divInt_den

theorem natural_length (a : ℕ) : (natural.put a).length = 2 * bits a + 1 := by
  change (count.put (bits a) ++ (flag.vec _).put (fun i : Fin (bits a) => a.testBit i.val)).length = _
  rw [List.length_append,flags_length,count_length]
  omega

theorem fraction_length (q : ℚ) : (fraction.put q).length =
    2 * bits q.num.natAbs + 2 * bits q.den + 3 := by
  change (flag.put (decide (q.num < 0)) ++ natural.put q.num.natAbs ++ natural.put q.den).length = _
  rw [List.length_append,List.length_append,natural_length,natural_length]
  have : (flag.put (decide (q.num < 0))).length = 1 := rfl
  omega

theorem from_length {q : ℚ} {l : ℕ} (h : (fraction.put q).length ≤ l) :
    q.num.natAbs < 2^l ∧ q.den < 2^l := by
  rw [fraction_length] at h
  exact ⟨lt_of_lt_of_le (Nat.lt_log2_self (n:=q.num.natAbs))
    (Nat.pow_le_pow_right (by decide) (show bits q.num.natAbs ≤ l by omega)),
    lt_of_lt_of_le (Nat.lt_log2_self (n:=q.den))
    (Nat.pow_le_pow_right (by decide) (show bits q.den ≤ l by omega))⟩

end KuhnLine.Codec

#print axioms KuhnLine.Codec.flags_length
#print axioms KuhnLine.Codec.natural
#print axioms KuhnLine.Codec.signedValue
#print axioms KuhnLine.Codec.signed
#print axioms KuhnLine.Codec.fraction
#print axioms KuhnLine.Codec.natural_length
#print axioms KuhnLine.Codec.fraction_length
#print axioms KuhnLine.Codec.from_length
