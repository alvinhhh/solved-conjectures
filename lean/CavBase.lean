import Mathlib.Logic.Function.Basic

/-! A partial square uses only its specified cells. Labels outside the support are ignored. -/
namespace BinaryTrade

variable {A : Type}

def Three (P : A → Prop) : Prop :=
  ∃ i j k : A, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ∀ x, P x ↔ x = i ∨ x = j ∨ x = k

def Cycle (P : A → Prop) (w b : A → A) : Prop :=
  ∃ i j k : A, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ (∀ x, P x ↔ x = i ∨ x = j ∨ x = k) ∧
    b i = w j ∧ b j = w k ∧ b k = w i

def Latin (D : A → A → Prop) (w : A → A → A) : Prop :=
  (∀ r c d, D r c → D r d → w r c = w r d → c = d) ∧
  (∀ r t c, D r c → D t c → w r c = w t c → r = t)

def Mate (D : A → A → Prop) (w b : A → A → A) : Prop :=
  Latin D w ∧ Latin D b ∧ (∀ r c, D r c → b r c ≠ w r c) ∧
  (∀ r s, (∃ c, D r c ∧ w r c = s) ↔ ∃ c, D r c ∧ b r c = s) ∧
  (∀ c s, (∃ r, D r c ∧ w r c = s) ↔ ∃ r, D r c ∧ b r c = s)

def Minimal (D : A → A → Prop) (w : A → A → A) : Prop :=
  ∀ (E : A → A → Prop) (m : A → A → A),
    (∀ r c, E r c → D r c) → (∃ r c, E r c) → Mate E w m →
      ∀ r c, D r c → E r c

def Regular (R : A → Prop) (D : A → A → Prop) (w : A → A → A) : Prop :=
  (∀ r c, D r c → R r ∧ R c ∧ R (w r c)) ∧
  ∀ x, R x → Three (D x) ∧ Three (fun r => D r x) ∧
    Three (fun r => ∃ c, D r c ∧ w r c = x)

def Joined (R : A → Prop) (D : A → A → Prop) : Prop :=
  ∀ Q : A → Prop, (∀ r t c, D r c → D t c → Q r → Q t) →
    ∀ r t, R r → R t → Q r → Q t

def Forced (D : A → A → Prop) (w b : A → A → A) : Prop :=
  ∀ r c t, D r c → (∃ j, D r j ∧ w r j = t) → (∃ i, D i c ∧ w i c = t) →
    t ≠ w r c → t = b r c

def Layout (R : A → Prop) (D : A → A → Prop) (w b : A → A → A) : Prop :=
  (∀ r c, D r c → R r ∧ R c) ∧
  (∀ r, R r → Cycle (D r) (w r) (b r)) ∧
  (∀ c, R c → Cycle (fun r => D r c) (fun r => w r c) (fun r => b r c)) ∧
  (∀ x r, (∃ c, D r c ∧ w r c = x) ↔ D x r) ∧
  Forced D w b ∧ Joined R D

end BinaryTrade

#print axioms BinaryTrade.Three
#print axioms BinaryTrade.Cycle
#print axioms BinaryTrade.Latin
#print axioms BinaryTrade.Mate
#print axioms BinaryTrade.Minimal
#print axioms BinaryTrade.Regular
#print axioms BinaryTrade.Joined
#print axioms BinaryTrade.Forced
#print axioms BinaryTrade.Layout
