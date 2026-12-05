import Mathlib

/-!
# δ⁻(n,2) = 3 for n ≥ 4  (problems/automata-min-indegree)

Human-owned statement file. The human author approved the statement on 2026-12-05
("n ≥ 4 なら δ⁻(n,2) = 3。(a) どの写像 f にも、名前の付け方 π と、見ているスイッチが3個以下の
スイッチ i がある。(b) ある写像 f では、どの名前の付け方 π でも、全てのスイッチが3個以上の
スイッチを見ている", explanation.md §5) and allowed Claude to write this file. LLM agents that
prove the statement must not edit this file.

Correspondence with problems/automata-min-indegree/problem.md (Bridoux–Perrot–Picard Marchetto–Richard,
arXiv:2301.01958):
* states `{0,1}ⁿ` are `Fin n → Bool`; a network is any map `f : State n → State n` (not only bijections);
* isomorphism: `h = π ∘ f ∘ π⁻¹` for an arbitrary permutation `π` of the whole state space;
* `h` depends on input `j` in coordinate `i` iff some `x` and the `x'` obtained by flipping only
  coordinate `j` give `h x' i ≠ h x i`; loops (`i = j`) are counted in the in-degree;
* `δ⁻(f) ≤ d` iff some conjugate has a vertex of in-degree `≤ d`; `δ⁻(n,2) = max_f δ⁻(f)`.
So `MainStatement` says exactly `δ⁻(n,2) = 3` for every `n ≥ 4`.
-/

namespace Formal.Problems.DeltaMinIndegree

open Classical

/-- The state space `{0,1}ⁿ`. -/
abbrev State (n : ℕ) := Fin n → Bool

/-- Coordinate `i` of `h` depends on input `j`: flipping coordinate `j` alone can change `(h x) i`. -/
def DependsOn {n : ℕ} (h : State n → State n) (i j : Fin n) : Prop :=
  ∃ x : State n, h (Function.update x j (!x j)) i ≠ h x i

/-- In-degree of vertex `i` in the interaction graph `G(h)` (loops counted). -/
noncomputable def inDeg {n : ℕ} (h : State n → State n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => DependsOn h i j)).card

/-- The network `π ∘ f ∘ π⁻¹`, isomorphic to `f`. -/
def conj {n : ℕ} (π : Equiv.Perm (State n)) (f : State n → State n) : State n → State n :=
  π ∘ f ∘ π.symm

/-- `δ⁻(n,2) = 3` for every `n ≥ 4`:
(a) every map has a conjugate with a vertex of in-degree at most 3, and
(b) some map has, in every conjugate, every vertex of in-degree at least 3. -/
def MainStatement : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ f : State n → State n, ∃ π : Equiv.Perm (State n), ∃ i : Fin n, inDeg (conj π f) i ≤ 3) ∧
    (∃ f : State n → State n, ∀ π : Equiv.Perm (State n), ∀ i : Fin n, 3 ≤ inDeg (conj π f) i)

end Formal.Problems.DeltaMinIndegree
