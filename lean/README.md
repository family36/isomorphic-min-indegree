# Lean formalization

This folder contains a proof that δ⁻(n,2) = 3 for every n ≥ 4, in Lean 4 (version 4.36.0) with Mathlib (tag v4.36.0).

- `Formal/Problems/DeltaMinIndegree.lean`: the statement `MainStatement`, with its definitions.
  - States are `Fin n → Bool`.
  - A network is any map from states to states.
  - Conjugation uses an arbitrary permutation of the state space.
  - Coordinate i depends on input j if flipping x_j alone can change output i, so loops are counted.
  
  The file's header comment records how the statement corresponds to the source paper.
- `Formal/Proofs/DeltaMinIndegree.lean`: `theorem Formal.Proofs.DeltaMinIndegree.main : MainStatement`.

| File | Contents | Paper |
|---|---|---|
| `DeltaCut.lean` | The cut lemma for d = 2, direction (⇒) | Prop. 2.1 |
| `DeltaLower.lean` | The lower bound: a map that has, in every conjugate, every in-degree ≥ 3 | Thm. 4.1 |
| `DeltaPoly.lean` | The bit lemma (via Lucas' theorem); the degree and value of the divisibility polynomials | Lemma 3.1 |
| `DeltaParity.lean` | Existence of a balanced cut with both crossing counts divisible by 2ⁿ⁻³. Lemma 3.2 is replaced by Mathlib's Chevalley–Warning theorem `char_dvd_card_solutions`. | Thm. 3.3 |
| `DeltaRelabel.lean` | From such a cut, a conjugate with a vertex of in-degree ≤ 3 | Prop. 2.1 (⇐), case (A) |

## Build

```sh
cd lean
lake exe cache get     # prebuilt Mathlib
lake build
```

Then check the axioms:

```lean
import Formal.Proofs.DeltaMinIndegree
#print axioms Formal.Proofs.DeltaMinIndegree.main
-- 'Formal.Proofs.DeltaMinIndegree.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry` or `admit` is used.

## Not formalized

- The values δ⁻(2,2) = 1 and δ⁻(3,2) = 2.
- Direction (⇐) of Proposition 2.1 for condition (B).
- The computations.

The proofs were written by Claude Code agents (Claude Opus 5.5) and re-checked on the author's computer.
