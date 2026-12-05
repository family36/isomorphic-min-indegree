import Formal.Proofs.DeltaCut
import Formal.Proofs.DeltaParity

/-!
# M5: the relabelling (Proposition 2.1 (⇐), case (A), `d = 3`)

Given a balanced `C` (as `c : State n → Bool`) with `α ≡ β ≡ 0 (mod 2^(n-3))`, we build `π` with
`π x i = c x` and `c (f x) = g (π x)`, where `g` depends only on the coordinates `i, j₁, j₂`.
Then coordinate `i` of `conj π f` is `g`, so its in-degree is at most `3`.
-/

namespace Formal.Proofs.DeltaMinIndegree

local notation "State" => Formal.Problems.DeltaMinIndegree.State
local notation "Dep" => Formal.Problems.DeltaMinIndegree.DependsOn
local notation "inDeg" => Formal.Problems.DeltaMinIndegree.inDeg
local notation "conj" => Formal.Problems.DeltaMinIndegree.conj

open Finset

/-- Two finite types with labellings whose fibres have equal sizes are in label-preserving
bijection. -/
theorem exists_equiv_of_card_fiber {X Y K : Type*} [Fintype X] [Fintype Y] [DecidableEq K]
    (p : X → K) (q : Y → K)
    (h : ∀ k, (univ.filter (fun x => p x = k)).card = (univ.filter (fun y => q y = k)).card) :
    ∃ e : X ≃ Y, ∀ x, q (e x) = p x := by
  classical
  let ef : ∀ k, {x // p x = k} ≃ {y // q y = k} := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h k)
  let e : X ≃ Y := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv q))
  refine ⟨e, fun x => ?_⟩
  simp only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (ef (p x) _).2

theorem flip_apply_ne {n : ℕ} {j k : Fin n} (h : k ≠ j) (y : State n) : flip j y k = y k := by
  simp [flip, Function.update_of_ne h]

/-- Halving by the flip at `j`. -/
theorem card_half {n : ℕ} (j : Fin n) (P : State n → Prop) [DecidablePred P]
    (hP : ∀ y, P (flip j y) ↔ P y) (b : Bool) :
    2 * (univ.filter (fun y => P y ∧ y j = b)).card = (univ.filter P).card := by
  classical
  have h1 := card_split_bool P (fun y => y j)
  have h2 : (univ.filter (fun y => P y ∧ y j = true)).card =
      (univ.filter (fun y => P y ∧ y j = false)).card := by
    rw [card_filter_flip j]
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, hP, flip_apply_self]
    cases y j <;> simp
  cases b <;> omega

theorem card_fiber3 {n : ℕ} (hn : 3 ≤ n) (i j₁ j₂ : Fin n) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
    (h12 : j₂ ≠ j₁) (a b c : Bool) :
    (univ.filter (fun y : State n => y i = a ∧ y j₁ = b ∧ y j₂ = c)).card = 2 ^ (n - 3) := by
  classical
  have s1 := card_half i (fun _ => True) (fun _ => Iff.rfl) a
  have s2 := card_half j₁ (fun y : State n => y i = a)
    (fun y => by simp only [flip_apply_ne h1.symm]) b
  have s3 := card_half j₂ (fun y : State n => y i = a ∧ y j₁ = b)
    (fun y => by simp only [flip_apply_ne h2.symm, flip_apply_ne h12.symm]) c
  simp only [true_and, filter_true, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at s1
  simp only [and_assoc] at s3
  have e : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  omega

/-- The code4 `2 u₁ + u₂ ∈ {0,1,2,3}`. -/
def code4 (u₁ u₂ : Bool) : ℕ := 2 * u₁.toNat + u₂.toNat

/-- The local function of coordinate `i` after relabelling. -/
def gfun (A B : ℕ) (b u₁ u₂ : Bool) : Bool := if b then decide (code4 u₁ u₂ < A) else
  decide (code4 u₁ u₂ < B)

theorem gfun_true (A B : ℕ) (u₁ u₂ : Bool) : gfun A B true u₁ u₂ = decide (code4 u₁ u₂ < A) := rfl
theorem gfun_false (A B : ℕ) (u₁ u₂ : Bool) : gfun A B false u₁ u₂ = decide (code4 u₁ u₂ < B) :=
  rfl

theorem card_g {n : ℕ} (hn : 3 ≤ n) (i j₁ j₂ : Fin n) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
    (h12 : j₂ ≠ j₁) (A B : ℕ) (b b' : Bool) :
    (univ.filter (fun y : State n => y i = b ∧ gfun A B (y i) (y j₁) (y j₂) = b')).card =
      ∑ u : Bool × Bool, if gfun A B b u.1 u.2 = b' then 2 ^ (n - 3) else 0 := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun y : State n => (y j₁, y j₂)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun u _ => ?_)
  split_ifs with hu
  · rw [← card_fiber3 hn i j₁ j₂ h1 h2 h12 b u.1 u.2]
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hb, _⟩, e1, e2⟩; exact ⟨hb, e1, e2⟩
    · rintro ⟨hb, e1, e2⟩; refine ⟨⟨hb, ?_⟩, e1, e2⟩; rw [hb, e1, e2]; exact hu
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy he
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨hb, hg⟩ := hy
    subst he
    rw [← hb] at hu
    exact hu hg

theorem sum_gfun (m A B : ℕ) (hA : A ≤ 4) (hB : B ≤ 4) :
    (∑ u : Bool × Bool, if gfun A B true u.1 u.2 = true then m else 0) = A * m ∧
    (∑ u : Bool × Bool, if gfun A B true u.1 u.2 = false then m else 0) = (4 - A) * m ∧
    (∑ u : Bool × Bool, if gfun A B false u.1 u.2 = true then m else 0) = B * m ∧
    (∑ u : Bool × Bool, if gfun A B false u.1 u.2 = false then m else 0) = (4 - B) * m := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, gfun, code4, ite_true, ite_false,
    Bool.false_eq_true]
  interval_cases A <;> interval_cases B <;> simp <;> omega

/-- **M5.** A balanced `C` with `α ≡ β ≡ 0 (mod 2^(n-3))` gives a conjugate of `f` with a
coordinate of in-degree at most `3`. -/
theorem relabel {n : ℕ} (hn : 3 ≤ n) (f : State n → State n) (c : State n → Bool)
    (hC : (univ.filter (fun v => c v = true)).card = 2 ^ (n - 1))
    (hα : 2 ^ (n - 3) ∣ (univ.filter (fun v => c v = true ∧ c (f v) = false)).card)
    (hβ : 2 ^ (n - 3) ∣ (univ.filter (fun v => c v = false ∧ c (f v) = true)).card) :
    ∃ π : Equiv.Perm (State n), ∃ i : Fin n, inDeg (conj π f) i ≤ 3 := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let j₂ : Fin n := ⟨2, by omega⟩
  have h1 : j₁ ≠ i := by simp [i, j₁, Fin.ext_iff]
  have h2 : j₂ ≠ i := by simp [i, j₂, Fin.ext_iff]
  have h12 : j₂ ≠ j₁ := by simp [j₁, j₂, Fin.ext_iff]
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (n - 3) := ⟨_, rfl⟩
  have e1 : 2 ^ (n - 1) = 4 * m := by
    rw [hm, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have e0 : 2 ^ n = 8 * m := by
    rw [hm, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  rw [← hm] at hα hβ
  rw [e1] at hC
  obtain ⟨a, ha⟩ := hα
  obtain ⟨b, hb⟩ := hβ
  -- the four classes on the `x` side
  have sC := card_split_bool (fun v => c v = true) (fun v => c (f v))
  have sN := card_split_bool (fun v => c v = false) (fun v => c (f v))
  have sAll := card_split_bool (fun _ : State n => True) c
  have u1 : univ.filter (fun v : State n => True ∧ c v = true) =
      univ.filter (fun v => c v = true) := by ext; simp
  have u2 : univ.filter (fun v : State n => True ∧ c v = false) =
      univ.filter (fun v => c v = false) := by ext; simp
  have u3 : (univ.filter (fun _ : State n => True)).card = 8 * m := by
    rw [filter_true, card_univ]; simp [e0]
  rw [u1, u2, u3] at sAll
  have hm0 : 0 < m := hm ▸ Nat.two_pow_pos _
  have ha4 : a ≤ 4 := Nat.le_of_mul_le_mul_left (by omega : m * a ≤ m * 4) hm0
  have hb4 : b ≤ 4 := Nat.le_of_mul_le_mul_left (by omega : m * b ≤ m * 4) hm0
  -- relabelling target
  let g : State n → Bool := fun y => gfun (4 - a) b (y i) (y j₁) (y j₂)
  have hcnt : ∀ k : Bool × Bool,
      (univ.filter (fun x => (c x, c (f x)) = k)).card =
        (univ.filter (fun y : State n => (y i, g y) = k)).card := by
    rintro ⟨k₁, k₂⟩
    have ey : (univ.filter (fun y : State n => (y i, g y) = (k₁, k₂))).card =
        ∑ u : Bool × Bool, if gfun (4 - a) b k₁ u.1 u.2 = k₂ then m else 0 := by
      rw [hm, ← card_g hn i j₁ j₂ h1 h2 h12 (4 - a) b k₁ k₂]
      congr 1
    have ex : (univ.filter (fun x => (c x, c (f x)) = (k₁, k₂))).card =
        (univ.filter (fun x => c x = k₁ ∧ c (f x) = k₂)).card := by
      congr 1
    rw [ey, ex]
    obtain ⟨s1, s2, s3, s4⟩ := sum_gfun m (4 - a) b (by omega) hb4
    have hma : m * a + (4 - a) * m = 4 * m := by
      rw [mul_comm, ← add_mul]; congr 1; omega
    have hmb : m * b + (4 - b) * m = 4 * m := by
      rw [mul_comm, ← add_mul]; congr 1; omega
    have h44 : (4 - (4 - a)) * m = m * a := by rw [show 4 - (4 - a) = a by omega, mul_comm]
    have hbm : b * m = m * b := mul_comm _ _
    clear hm e1 e0
    cases k₁ <;> cases k₂ <;> omega
  obtain ⟨π, hπ⟩ := exists_equiv_of_card_fiber (fun x => (c x, c (f x)))
    (fun y : State n => (y i, g y)) hcnt
  have hπi : ∀ x, π x i = c x := fun x => (Prod.ext_iff.1 (hπ x)).1
  have hπg : ∀ x, g (π x) = c (f x) := fun x => (Prod.ext_iff.1 (hπ x)).2
  refine ⟨π, i, ?_⟩
  have hh : ∀ y, conj π f y i = g y := by
    intro y
    simp only [Formal.Problems.DeltaMinIndegree.conj, Function.comp_apply, hπi]
    rw [← hπg, Equiv.apply_symm_apply]
  have hsub : univ.filter (fun j => Dep (conj π f) i j) ⊆ {i, j₁, j₂} := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨y, hy⟩ := hj
    by_contra hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    apply hy
    rw [hh, hh]
    simp only [g, Function.update_of_ne (Ne.symm hnot.1), Function.update_of_ne (Ne.symm hnot.2.1),
      Function.update_of_ne (Ne.symm hnot.2.2)]
  calc inDeg (conj π f) i ≤ ({i, j₁, j₂} : Finset (Fin n)).card := card_le_card hsub
    _ ≤ 3 := card_le_three

end Formal.Proofs.DeltaMinIndegree
