import Mathlib

/-!
# M4, part 1: the polynomial tools over `ZMod 2` (Lemma 3.1 and the `D_a` polynomials)

For a family `y : ι → MvPolynomial σ (ZMod 2)` put `e_r(y) = ∑_{|t| = r} ∏_{ℓ ∈ t} y_ℓ` and
`D_a(y) = ∏_{j < a} (1 + e_{2^j}(y))`. At a point `x`, `D_a(y)(x) = 1` iff `2^a` divides
`W = #{ℓ | y_ℓ(x) = 1}`, and `deg D_a(y) ≤ (2^a - 1) · max deg y_ℓ`.
-/

namespace Formal.Proofs.DeltaMinIndegree

open Finset MvPolynomial

/-! ### Bits of binomial coefficients (Lemma 3.1, via Lucas) -/

theorem choose_two_pow_mod_two (j : ℕ) : ∀ W : ℕ, W.choose (2 ^ j) % 2 = W / 2 ^ j % 2 := by
  induction j with
  | zero => intro W; simp
  | succ j ih =>
    intro W
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := W) (k := 2 ^ (j + 1))
      (p := 2)
    have h1 : 2 ^ (j + 1) % 2 = 0 := by rw [pow_succ]; simp
    have h2 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; simp
    rw [h1, h2, Nat.choose_zero_right, one_mul] at h
    rw [h, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem two_pow_dvd_iff_bits (a : ℕ) : ∀ W : ℕ, 2 ^ a ∣ W ↔ ∀ j < a, W / 2 ^ j % 2 = 0 := by
  induction a with
  | zero => intro W; simp
  | succ a ih =>
    intro W
    constructor
    · intro h j hj
      have ha : 2 ^ a ∣ W := (pow_dvd_pow 2 (Nat.le_succ a)).trans h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (ih W).1 ha j hj
      · obtain ⟨k, rfl⟩ := h
        rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        simp
    · intro h
      have ha := (ih W).2 (fun j hj => h j (by omega))
      obtain ⟨k, rfl⟩ := ha
      have hk := h a (by omega)
      rw [Nat.mul_div_cancel_left _ (by positivity)] at hk
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hk)

/-! ### The polynomials -/

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e_r(y_1, …, y_M)`. -/
noncomputable def esymmOf (y : ι → MvPolynomial σ (ZMod 2)) (r : ℕ) : MvPolynomial σ (ZMod 2) :=
  ∑ t ∈ powersetCard r (univ : Finset ι), ∏ l ∈ t, y l

/-- `D_a(y) = ∏_{j<a} (1 + e_{2^j}(y))`. -/
noncomputable def Dpoly (y : ι → MvPolynomial σ (ZMod 2)) (a : ℕ) : MvPolynomial σ (ZMod 2) :=
  ∏ j ∈ range a, (1 + esymmOf y (2 ^ j))

theorem totalDegree_esymmOf (y : ι → MvPolynomial σ (ZMod 2)) (d : ℕ)
    (hy : ∀ l, (y l).totalDegree ≤ d) (r : ℕ) : (esymmOf y r).totalDegree ≤ r * d := by
  unfold esymmOf
  apply totalDegree_finsetSum_le
  intro t ht
  rw [mem_powersetCard] at ht
  calc (∏ l ∈ t, y l).totalDegree ≤ ∑ l ∈ t, (y l).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ l ∈ t, d := sum_le_sum (fun l _ => hy l)
    _ = r * d := by rw [sum_const, ht.2, smul_eq_mul]

theorem totalDegree_Dpoly (y : ι → MvPolynomial σ (ZMod 2)) (d : ℕ)
    (hy : ∀ l, (y l).totalDegree ≤ d) (a : ℕ) : (Dpoly y a).totalDegree + d ≤ 2 ^ a * d := by
  induction a with
  | zero => simp [Dpoly]
  | succ a ih =>
    unfold Dpoly at ih ⊢
    rw [prod_range_succ]
    have h1 := totalDegree_mul (∏ j ∈ range a, (1 + esymmOf y (2 ^ j))) (1 + esymmOf y (2 ^ a))
    have h2 : (1 + esymmOf y (2 ^ a)).totalDegree ≤ 2 ^ a * d := by
      refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_esymmOf y d hy _))
      simp
    have h3 : 2 ^ (a + 1) * d = 2 ^ a * d + 2 ^ a * d := by ring
    omega

/-- In `ZMod 2` every element is `0` or `1`. -/
theorem zmod2_eq_ite : ∀ v : ZMod 2, v = if v = 1 then 1 else 0 := by decide

theorem eval_esymmOf (y : ι → MvPolynomial σ (ZMod 2)) (x : σ → ZMod 2) (r : ℕ) :
    eval x (esymmOf y r) = ((univ.filter (fun l => eval x (y l) = 1)).card.choose r : ZMod 2) := by
  classical
  set S := univ.filter (fun l => eval x (y l) = 1)
  unfold esymmOf
  rw [map_sum]
  have : ∀ t ∈ powersetCard r (univ : Finset ι),
      eval x (∏ l ∈ t, y l) = if t ⊆ S then 1 else 0 := by
    intro t _
    rw [map_prod]
    rw [prod_congr rfl (fun l _ => zmod2_eq_ite (eval x (y l))), prod_boole]
    congr 1
    apply propext
    constructor
    · intro h l hl; simpa [S] using h l hl
    · intro h l hl; simpa [S] using h hl
  rw [sum_congr rfl this, sum_boole]
  congr 2
  rw [← card_powersetCard r S]
  congr 1
  ext t
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto

theorem eval_one_add_esymm (y : ι → MvPolynomial σ (ZMod 2)) (x : σ → ZMod 2) (j : ℕ) :
    eval x (1 + esymmOf y (2 ^ j)) =
      if (univ.filter (fun l => eval x (y l) = 1)).card / 2 ^ j % 2 = 0 then 1 else 0 := by
  rw [map_add, map_one, eval_esymmOf, ← ZMod.natCast_mod, choose_two_pow_mod_two]
  have : ∀ k : ℕ, k % 2 = 0 ∨ k % 2 = 1 := fun k => Nat.mod_two_eq_zero_or_one k
  rcases this ((univ.filter (fun l => eval x (y l) = 1)).card / 2 ^ j) with h | h <;>
    rw [h] <;> simp; decide

theorem eval_Dpoly (y : ι → MvPolynomial σ (ZMod 2)) (x : σ → ZMod 2) (a : ℕ) :
    eval x (Dpoly y a) =
      if 2 ^ a ∣ (univ.filter (fun l => eval x (y l) = 1)).card then 1 else 0 := by
  classical
  unfold Dpoly
  rw [map_prod, prod_congr rfl (fun j _ => eval_one_add_esymm y x j), prod_boole]
  simp only [mem_range, two_pow_dvd_iff_bits]

end Formal.Proofs.DeltaMinIndegree
