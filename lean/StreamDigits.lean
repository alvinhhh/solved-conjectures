import StreamCompare
import StreamRadix

/-! Each coordinate is packed modulo a small positive radix. Equality
of all the digits implies equality of the raw column, in descending order. -/
noncomputable section
namespace BinomialRows.Stream

def digits (d n P ℓ Z : ℕ) (h : Fin (d+1)) :=
  radix (stretch d * (Z * P) * scale d n h.val) (scale d n h.val) (ℓ^(h.val+1))

variable {d n P a ℓ Z : ℕ}

abbrev Payload (d n P ℓ Z : ℕ) := (h : Fin (d+1)) → Fin (digits d n P ℓ Z h)

def pack (n ℓ Z : ℕ) (c : Column d P) : Payload d n P ℓ Z :=
  fun h => ⟨(c h).val % digits d n P ℓ Z h,
    Nat.mod_lt _ (by unfold digits radix; exact Nat.succ_pos _)⟩

variable {α : Type*} {z : α} [NeZero P]
  {c e f : Grid z d P} {s : ℤ} {t : Other z → ℤ}

theorem Agrees.raw_lt (he : Agrees n a ℓ c e s t) (hf : Agrees n a ℓ c f s t)
    (hn : 0 < n) (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hgood : Passes n a ℓ Z c)
    (j : Other z) (h : Fin (d+1)) (hh : ∀ k, h < k → e j k = f j k) :
    (e j h).val < (f j h).val + digits d n P ℓ Z h := by
  have hq := he.rounded hf hℓ hd hgood j h hh
  rw [Nat.mul_assoc (stretch d)] at hq
  exact narrow (scale_pos hd hn _) (Nat.pow_pos hℓ) hq

theorem Agrees.decode (he : Agrees n a ℓ c e s t) (hf : Agrees n a ℓ c f s t)
    (hn : 0 < n) (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hgood : Passes n a ℓ Z c)
    (j : Other z) (hpack : pack n ℓ Z (e j) = pack n ℓ Z (f j)) : e j = f j := by
  suffices aux : ∀ m : ℕ, ∀ h : Fin (d+1), d-h.val < m → e j h = f j h by
    exact funext fun h => aux (d+1) h (by omega)
  intro m
  induction m with
  | zero => intro h hm; omega
  | succ m ih =>
    intro h hm
    have step (i : Fin (d+1)) (hi : h < i) : e j i = f j i := ih i (by omega)
    apply ZMod.val_injective P
    exact recover_mod (he.raw_lt hf hn hℓ hd hgood j h step)
      (hf.raw_lt he hn hℓ hd hgood j h (fun i hi => (step i hi).symm))
      (congrArg Fin.val (congrFun hpack h))

end BinomialRows.Stream

#print axioms BinomialRows.Stream.digits
#print axioms BinomialRows.Stream.Payload
#print axioms BinomialRows.Stream.pack
#print axioms BinomialRows.Stream.Agrees.raw_lt
#print axioms BinomialRows.Stream.Agrees.decode
