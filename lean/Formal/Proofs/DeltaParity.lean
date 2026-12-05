import Formal.Problems.DeltaMinIndegree
import Formal.Proofs.DeltaPoly

/-!
# M4: existence of a balanced cut with `α ≡ β ≡ 0 (mod 2^(n-3))` (Theorem 3.3)
-/

namespace Formal.Proofs.DeltaMinIndegree

local notation "State" => Formal.Problems.DeltaMinIndegree.State

open Finset MvPolynomial

theorem card_split_bool {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (b : α → Bool) :
    (univ.filter (fun v => p v ∧ b v = true)).card +
      (univ.filter (fun v => p v ∧ b v = false)).card = (univ.filter p).card := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1; ext v; cases hb : b v <;> simp [hb]
  · rw [disjoint_filter]; intro v _ h1 h2; rw [h1.2] at h2; simp at h2

/-- **Theorem 3.3.** For `n ≥ 3` every map has a balanced `C` with `α ≡ β ≡ 0 (mod 2^(n-3))`. -/
theorem parity_cut {n : ℕ} (hn : 3 ≤ n) (f : State n → State n) :
    ∃ c : State n → Bool, (univ.filter (fun v => c v = true)).card = 2 ^ (n - 1) ∧
      2 ^ (n - 3) ∣ (univ.filter (fun v => c v = true ∧ c (f v) = false)).card ∧
      2 ^ (n - 3) ∣ (univ.filter (fun v => c v = false ∧ c (f v) = true)).card := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (n - 3) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_two_pow
  have e1 : 2 ^ (n - 1) = 4 * m := by
    rw [hm, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have e0 : 2 ^ n = 8 * m := by
    rw [hm, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  let v₀ : State n := fun _ => false
  let σ := {v : State n // v ≠ v₀}
  have hσ : Fintype.card σ = 8 * m - 1 := by
    rw [← e0]
    simp [σ, Fintype.card_subtype_compl]
  let Xv : State n → MvPolynomial σ (ZMod 2) := fun v => if h : v = v₀ then 0 else X ⟨v, h⟩
  have hXdeg : ∀ v, (Xv v).totalDegree ≤ 1 := by
    intro v; simp only [Xv]; split_ifs
    · simp
    · exact (totalDegree_X _).le
  let yk : State n → MvPolynomial σ (ZMod 2) := Xv
  let yt : State n → MvPolynomial σ (ZMod 2) := fun v => Xv (f v)
  let ys : State n → MvPolynomial σ (ZMod 2) := fun v => Xv v * Xv (f v)
  have hysdeg : ∀ v, (ys v).totalDegree ≤ 2 := fun v =>
    (totalDegree_mul _ _).trans (by have := hXdeg v; have := hXdeg (f v); omega)
  let P := Dpoly yk (n - 1) * Dpoly yt (n - 3) * Dpoly ys (n - 3)
  have hPdeg : (P - 1).totalDegree < Fintype.card σ := by
    have h1 := totalDegree_Dpoly yk 1 hXdeg (n - 1)
    have h2 := totalDegree_Dpoly yt 1 (fun v => hXdeg (f v)) (n - 3)
    have h3 := totalDegree_Dpoly ys 2 hysdeg (n - 3)
    rw [e1] at h1; rw [← hm] at h2 h3
    have h4 := totalDegree_mul (Dpoly yk (n - 1) * Dpoly yt (n - 3)) (Dpoly ys (n - 3))
    have h5 := totalDegree_mul (Dpoly yk (n - 1)) (Dpoly yt (n - 3))
    have h6 := totalDegree_sub P 1
    rw [totalDegree_one] at h6
    rw [hσ]
    have : P.totalDegree ≤ 7 * m - 4 := by simp only [P]; omega
    omega
  -- evaluation
  let xv : (σ → ZMod 2) → State n → ZMod 2 := fun x v => if h : v = v₀ then 0 else x ⟨v, h⟩
  have hXev : ∀ x v, eval x (Xv v) = xv x v := by
    intro x v; simp only [Xv, xv]; split_ifs <;> simp
  have hPev : ∀ x, eval x P = 1 ↔
      (2 ^ (n - 1) ∣ (univ.filter (fun v => xv x v = 1)).card ∧
       2 ^ (n - 3) ∣ (univ.filter (fun v => xv x (f v) = 1)).card ∧
       2 ^ (n - 3) ∣ (univ.filter (fun v => xv x v * xv x (f v) = 1)).card) := by
    intro x
    simp only [P, map_mul, eval_Dpoly, yk, yt, ys, hXev]
    split_ifs <;> simp_all
  -- Chevalley–Warning
  have hcw := char_dvd_card_solutions (K := ZMod 2) (σ := σ) 2 hPdeg
  simp only [map_sub, map_one, sub_eq_zero] at hcw
  have h0 : eval (0 : σ → ZMod 2) P = 1 := by
    rw [hPev]
    have : ∀ v, xv 0 v = 0 := by intro v; simp only [xv]; split_ifs <;> rfl
    simp [this]
  obtain ⟨⟨x, hx⟩, hne⟩ : ∃ y : {x : σ → ZMod 2 // eval x P = 1}, y ≠ ⟨0, h0⟩ := by
    apply Fintype.exists_ne_of_one_lt_card
    have : 0 < Fintype.card {x : σ → ZMod 2 // eval x P = 1} :=
      Fintype.card_pos_iff.2 ⟨⟨0, h0⟩⟩
    obtain ⟨k, hk⟩ := hcw
    omega
  have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
  rw [hPev] at hx
  obtain ⟨hk, ht, hs⟩ := hx
  refine ⟨fun v => decide (xv x v = 1), ?_, ?_, ?_⟩
  · -- `|C| = 4m`
    have hk' : (univ.filter (fun v => decide (xv x v = 1) = true)).card =
        (univ.filter (fun v => xv x v = 1)).card := by simp
    rw [hk', e1]
    rw [e1] at hk
    obtain ⟨a, ha⟩ := hk
    have hpos : 0 < (univ.filter (fun v => xv x v = 1)).card := by
      obtain ⟨s, hs⟩ : ∃ s, x s ≠ 0 := by
        by_contra hc; push Not at hc; exact hx0 (funext hc)
      apply card_pos.2
      refine ⟨s.1, ?_⟩
      simp only [mem_filter, mem_univ, true_and, xv, dif_neg s.2]
      revert hs; generalize x s = z; revert z; decide
    have hlt : (univ.filter (fun v => xv x v = 1)).card < 8 * m := by
      have : univ.filter (fun v => xv x v = 1) ⊆ univ.erase v₀ := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        simp only [mem_erase, mem_univ, and_true]
        intro h; subst h; simp [xv] at hv
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ _), card_univ] at this
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, e0] at this
      omega
    rw [ha] at hpos hlt ⊢
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · simp at hpos
      · ring
    · nlinarith
  · -- `α = |C| - |C ∩ T|`
    have hsplit := card_split_bool (fun v => decide (xv x v = 1) = true)
      (fun v => decide (xv x (f v) = 1))
    have e2 : (univ.filter (fun v => decide (xv x v = 1) = true ∧
        decide (xv x (f v) = 1) = true)).card =
        (univ.filter (fun v => xv x v * xv x (f v) = 1)).card := by
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
      revert v; intro v; generalize xv x v = a; generalize xv x (f v) = b
      revert a b; decide
    have e3 : (univ.filter (fun v => decide (xv x v = 1) = true)).card =
        (univ.filter (fun v => xv x v = 1)).card := by simp
    rw [e2, e3] at hsplit
    have hk' : 2 ^ (n - 3) ∣ (univ.filter (fun v => xv x v = 1)).card :=
      (pow_dvd_pow 2 (by omega)).trans hk
    rw [← hsplit] at hk'
    exact (Nat.dvd_add_right hs).1 hk'
  · -- `β = |T| - |C ∩ T|`
    have hsplit := card_split_bool (fun v => decide (xv x (f v) = 1) = true)
      (fun v => decide (xv x v = 1))
    have e2 : (univ.filter (fun v => decide (xv x (f v) = 1) = true ∧
        decide (xv x v = 1) = true)).card =
        (univ.filter (fun v => xv x v * xv x (f v) = 1)).card := by
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
      revert v; intro v; generalize xv x v = a; generalize xv x (f v) = b
      revert a b; decide
    have e3 : (univ.filter (fun v => decide (xv x (f v) = 1) = true)).card =
        (univ.filter (fun v => xv x (f v) = 1)).card := by simp
    have e4 : (univ.filter (fun v => decide (xv x (f v) = 1) = true ∧
        decide (xv x v = 1) = false)).card =
        (univ.filter (fun v => decide (xv x v = 1) = false ∧
          decide (xv x (f v) = 1) = true)).card := by
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [e2, e3, e4] at hsplit
    rw [← hsplit] at ht
    exact (Nat.dvd_add_right hs).1 ht

end Formal.Proofs.DeltaMinIndegree
