import StreamDigits
import StreamOffsets

/-! A finite encoding of all samples with a fixed label at one block.
A record consists of one signed shift and a column of digits per other letter. -/
noncomputable section
namespace BinomialRows.Stream
open Finset

def offsetKey (p d Z : ℕ) (i : ℤ) : ℕ := (i + (p*allowance d Z : ℕ)).toNat

theorem offsetKey_lt {i : ℤ} {p d Z : ℕ} (hZ : 0 < Z)
    (h : |i| ≤ ((p*allowance d Z : ℕ):ℤ)) :
    offsetKey p d Z i < shiftFactor p d * Z := by
  have he : shiftFactor p d * Z = 2*(p*allowance d Z)+Z := by
    unfold shiftFactor allowance
    ring
  rw [he,offsetKey]
  have hu := (abs_le.mp h).2
  omega

theorem offsetKey_inj {i j : ℤ} {p d Z : ℕ}
    (hi : |i| ≤ ((p*allowance d Z : ℕ):ℤ)) (hj : |j| ≤ ((p*allowance d Z : ℕ):ℤ))
    (he : offsetKey p d Z i = offsetKey p d Z j) : i = j := by
  have h := (abs_le.mp hi).1
  have g := (abs_le.mp hj).1
  unfold offsetKey at he
  omega

variable {α : Type*} {z : α} [Fintype (Other z)] [DecidableEq (Other z)]
  {n d P a ℓ Z : ℕ} [NeZero P]

theorem packed (c : Grid z d P) (hn : 0 < n) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hgood : Passes n a ℓ Z c) (hb : a+width d ℓ ≤ n)
    (hl : ℓ ≤ n) (hz : n^d ≤ ℓ^(d+1)) (hZ : 0 < Z)
    (S : Finset (Grid z d P)) (s : Grid z d P → ℤ) (t : Grid z d P → Other z → ℤ)
    (hs : ∀ e ∈ S, s e + ∑ j, t e j = 0)
    (he : ∀ e ∈ S, Agrees n a ℓ c e (s e) (t e)) :
    S.card ≤ (shiftFactor (Fintype.card (Other z)) d * Z *
      (∏ h, digits d n P ℓ Z h)) ^ Fintype.card (Other z) := by
  let p := Fintype.card (Other z)
  have bound (e : ↥S) (j) : |t e.val j| ≤ ((p*allowance d Z : ℕ):ℤ) :=
    (he _ e.property).offset_bound hℓ hd hgood hb hl hz hZ (hs _ e.property) j
  let key (e : ↥S) (j : Other z) : Fin (shiftFactor p d * Z) × Payload d n P ℓ Z :=
    (⟨offsetKey p d Z (t e.val j),offsetKey_lt hZ (bound e j)⟩,pack n ℓ Z (e.val j))
  have inj : Function.Injective key := by
    intro e f hk
    have ht : t e.val = t f.val := by
      funext j
      exact offsetKey_inj (bound e j) (bound f j) (congrArg (fun v => v.1.val) (congrFun hk j))
    have hu : s e.val = s f.val := by
      have h1 := hs _ e.property
      have h2 := hs _ f.property
      rw [ht] at h1
      omega
    have g := he _ e.property
    rw [ht,hu] at g
    apply Subtype.ext
    funext j
    exact g.decode (he _ f.property) hn hℓ hd hgood j (congrArg Prod.snd (congrFun hk j))
  simpa [p,Payload,Fintype.card_pi] using Fintype.card_le_of_injective key inj

end BinomialRows.Stream

#print axioms BinomialRows.Stream.offsetKey
#print axioms BinomialRows.Stream.offsetKey_lt
#print axioms BinomialRows.Stream.offsetKey_inj
#print axioms BinomialRows.Stream.packed
