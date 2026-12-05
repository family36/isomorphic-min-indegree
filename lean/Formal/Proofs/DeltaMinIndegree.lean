import Formal.Problems.DeltaMinIndegree
import Formal.Proofs.DeltaLower
import Formal.Proofs.DeltaParity
import Formal.Proofs.DeltaRelabel

/-! Proof of `Formal.Problems.DeltaMinIndegree.MainStatement`: δ⁻(n,2) = 3 for every n ≥ 4.
Part (a): `parity_cut` (Theorem 3.3) gives a balanced cut, `relabel` (Prop. 2.1 (⇐), case (A), d = 3)
turns it into a conjugate with a vertex of in-degree ≤ 3. Part (b): `lower_bound` (Theorem 4.1). -/

namespace Formal.Proofs.DeltaMinIndegree

theorem main : Formal.Problems.DeltaMinIndegree.MainStatement := by
  intro n hn
  refine ⟨fun f => ?_, lower_bound n hn⟩
  obtain ⟨c, hC, hα, hβ⟩ := parity_cut (by omega) f
  exact relabel (by omega) f c hC hα hβ

end Formal.Proofs.DeltaMinIndegree
