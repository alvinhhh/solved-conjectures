import TwinBase

namespace TwinTrade

variable {I P : Type}

private abbrev cA (i : I) : Cell I P := .inl i
private abbrev cB (i : I) : Cell I P := .inr (.inl i)
private abbrev cC (i : I) : Cell I P := .inr (.inr (.inl i))
private abbrev cD (i : I) : Cell I P := .inr (.inr (.inr (.inl i)))
private abbrev cE (i : I) : Cell I P := .inr (.inr (.inr (.inr (.inl i))))
private abbrev cF (u : P × Bool) : Cell I P := .inr (.inr (.inr (.inr (.inr u))))

/-- Value of `Q` on a row star, read off a canonical cell of the row. -/
private def rowR (Q : Cell I P → Prop) : Row I P → Prop
  | .inl false => ∃ i : I, Q (cA i)
  | .inl true => ∃ i : I, Q (cE i)
  | .inr (.inl i) => Q (cC i)
  | .inr (.inr a) => Q (cF (a, false))

/-- Value of `Q` on a column star, read off the canonical cell of the column. -/
private def colR (Q : Cell I P → Prop) : Label I → Prop
  | (true, i) => Q (cA i)
  | (false, i) => Q (cC i)

/-- Value of `Q` on a symbol star, read off the canonical white cell of the symbol. -/
private def symR (Q : Cell I P → Prop) : Label I → Prop
  | (true, i) => Q (cD i)
  | (false, i) => Q (cC i)

private theorem rho_const (p : Pattern I P) (Q : Cell I P → Prop) (hQ : Link p row Q) :
    ∀ i j : I, Q (cA i) ↔ Q (cA j) :=
  p.new_cycle (fun i : I => Q (cA i))
    (fun i => (hQ (cA i) (cB i) rfl rfl).trans (hQ (cB i) (cA (p.nxt (p.sw i))) rfl rfl))

private theorem sigma_const (p : Pattern I P) (Q : Cell I P → Prop) (hQ : Link p row Q) :
    ∀ i j : I, Q (cE i) ↔ Q (cE j) :=
  p.cycle (fun i : I => Q (cE i)) (fun i => (hQ (cE (p.nxt i)) (cE i) rfl rfl).symm)

private theorem row_canon (p : Pattern I P) (Q : Cell I P → Prop) (hQ : Link p row Q) :
    ∀ x : Cell I P, Q x ↔ rowR Q (row x)
  | .inl i => by
    have e : Q (cA i) ↔ ∃ j : I, Q (cA j) :=
      ⟨fun h => ⟨i, h⟩, fun ⟨j, h⟩ => (rho_const p Q hQ j i).mp h⟩
    exact e
  | .inr (.inl i) => by
    have e : Q (cB i) ↔ ∃ j : I, Q (cA j) :=
      ⟨fun h => ⟨i, (hQ (cA i) (cB i) rfl rfl).mpr h⟩,
       fun ⟨j, h⟩ => (hQ (cA i) (cB i) rfl rfl).mp ((rho_const p Q hQ j i).mp h)⟩
    exact e
  | .inr (.inr (.inl _)) => Iff.rfl
  | .inr (.inr (.inr (.inl i))) => (hQ (cC i) (cD i) rfl rfl).symm
  | .inr (.inr (.inr (.inr (.inl i)))) => by
    have e : Q (cE i) ↔ ∃ j : I, Q (cE j) :=
      ⟨fun h => ⟨i, h⟩, fun ⟨j, h⟩ => (sigma_const p Q hQ j i).mp h⟩
    exact e
  | .inr (.inr (.inr (.inr (.inr (_, false))))) => Iff.rfl
  | .inr (.inr (.inr (.inr (.inr (a, true))))) => by
    have e : black p (cF (a, true)) = white p (cF (a, false)) :=
      congrArg (fun j : I => ((false, p.nxt j) : Label I)) (p.swap (a, false)).symm
    exact hQ (cF (a, true)) (cF (a, false)) rfl e

private theorem col_canon (p : Pattern I P) (Q : Cell I P → Prop) (hQ : Link p (col p) Q) :
    ∀ x : Cell I P, Q x ↔ colR Q (col p x)
  | .inl _ => Iff.rfl
  | .inr (.inl i) => (hQ (cC i) (cB i) rfl rfl).symm
  | .inr (.inr (.inl _)) => Iff.rfl
  | .inr (.inr (.inr (.inl i))) => (hQ (cA i) (cD i) rfl rfl).symm
  | .inr (.inr (.inr (.inr (.inl i)))) => hQ (cE i) (cC i) rfl rfl
  | .inr (.inr (.inr (.inr (.inr u)))) =>
    (hQ (cF u) (cE (p.idx u)) rfl rfl).trans (hQ (cE (p.idx u)) (cC (p.idx u)) rfl rfl)

private theorem sym_canon (p : Pattern I P) (Q : Cell I P → Prop)
    (hQ : ∀ x y z : Cell I P, row x = row y → white p x = black p y → col p y = col p z →
      black p y = white p z → (Q x ↔ Q z)) :
    ∀ x : Cell I P, Q x ↔ symR Q (white p x)
  | .inl i => (hQ (cC i) (cD i) (cA i) rfl rfl rfl rfl).symm
  | .inr (.inl i) => hQ (cB i) (cA i) (cD i) rfl rfl rfl rfl
  | .inr (.inr (.inl _)) => Iff.rfl
  | .inr (.inr (.inr (.inl _))) => Iff.rfl
  | .inr (.inr (.inr (.inr (.inl i)))) =>
    hQ (cE i) (cE (p.nxt i)) (cC (p.nxt i)) rfl rfl rfl rfl
  | .inr (.inr (.inr (.inr (.inr (a, b))))) => by
    have e : white p (cF (a, b)) = black p (cF (flip (a, b))) :=
      congrArg (fun j : I => ((false, p.nxt j) : Label I)) (p.swap (a, b))
    have h1 : Q (cF (a, b)) ↔ Q (cE (p.idx (flip (a, b)))) :=
      hQ (cF (a, b)) (cF (flip (a, b))) (cE (p.idx (flip (a, b)))) rfl e rfl rfl
    have h2 : Q (cE (p.idx (flip (a, b)))) ↔ Q (cC (p.nxt (p.idx (flip (a, b))))) :=
      hQ (cE (p.idx (flip (a, b)))) (cE (p.nxt (p.idx (flip (a, b)))))
        (cC (p.nxt (p.idx (flip (a, b))))) rfl rfl rfl rfl
    have h3 : Q (cC (p.nxt (p.sw (p.idx (a, b))))) ↔ Q (cC (p.nxt (p.idx (flip (a, b))))) :=
      Iff.of_eq (congrArg (fun j : I => Q (cC (p.nxt j))) (p.swap (a, b)))
    exact (h1.trans h2).trans h3.symm

private theorem row_star (p : Pattern I P) : OneCycle p row := by
  intro Q hQ x y h
  exact (row_canon p Q hQ x).trans
    ((Iff.of_eq (congrArg (rowR Q) h)).trans (row_canon p Q hQ y).symm)

private theorem col_star (p : Pattern I P) : OneCycle p (col p) := by
  intro Q hQ x y h
  exact (col_canon p Q hQ x).trans
    ((Iff.of_eq (congrArg (colR Q) h)).trans (col_canon p Q hQ y).symm)

private theorem sym_star (p : Pattern I P) : SymbolCycles p := by
  intro Q hQ x z h
  exact (sym_canon p Q hQ x).trans
    ((Iff.of_eq (congrArg (symR Q) h)).trans (sym_canon p Q hQ z).symm)

theorem stars (p : Pattern I P) : OneCycle p row ∧ OneCycle p (col p) ∧ SymbolCycles p :=
  ⟨row_star p, col_star p, sym_star p⟩

end TwinTrade

#print axioms TwinTrade.stars
