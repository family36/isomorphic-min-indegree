import Formal.Problems.DeltaMinIndegree

/-!
# M1: the cut lemma (Proposition 2.1, direction (⇒), `d = 2`)

We work in the coordinates of `h = conj π f` directly: for a coordinate `i` put
`a = #{y | y i ∧ ¬ h y i}` and `b = #{y | ¬ y i ∧ h y i}`.
If `inDeg h i ≤ 2` then `(A) 2^(n-2) ∣ a, b` or `(B) a + b = 2^(n-1) ∧ 2^(n-3) ∣ b`.
-/

namespace Formal.Proofs.DeltaMinIndegree

local notation "State" => Formal.Problems.DeltaMinIndegree.State
local notation "Dep" => Formal.Problems.DeltaMinIndegree.DependsOn
local notation "inDeg" => Formal.Problems.DeltaMinIndegree.inDeg

open Finset

/-- A predicate depending only on the coordinates in `J` holds on a number of states
divisible by `2^(n - |J|)`. -/
theorem card_dvd_of_depends {n : ℕ} (J : Finset (Fin n)) (P : State n → Prop) [DecidablePred P]
    (hP : ∀ x y : State n, (∀ j ∈ J, x j = y j) → (P x ↔ P y)) :
    2 ^ (n - J.card) ∣ (univ.filter P).card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ J) (fun _ => Bool)
  let Q : ({j // j ∈ J} → Bool) → Prop := fun a => P (e.symm (a, fun _ => false))
  have key : ∀ x : State n, P x ↔ Q (e x).1 := by
    intro x; apply hP; intro j hj
    simp [e, Equiv.piEquivPiSubtypeProd, hj]
  rw [← Fintype.card_subtype]
  have h1 : Fintype.card {x // P x} =
      Fintype.card {p : ({j // j ∈ J} → Bool) × ({j // j ∉ J} → Bool) // Q p.1} :=
    Fintype.card_congr (e.subtypeEquiv key)
  rw [h1, Fintype.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Fintype.card_prod]
  apply Dvd.intro_left
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- If coordinate `i` of `h` does not depend on `j`, flipping `j` does not change `h x i`. -/
theorem eval_flip_of_not_dep {n : ℕ} {h : State n → State n} {i j : Fin n} (hj : ¬ Dep h i j)
    (x : State n) : h (Function.update x j (!x j)) i = h x i := by
  by_contra hc
  exact hj ⟨x, hc⟩

/-- Coordinate `i` of `h` only depends on the coordinates on which it depends. -/
theorem eval_eq_of_agree {n : ℕ} (h : State n → State n) (i : Fin n) :
    ∀ x y : State n, (∀ j, Dep h i j → x j = y j) → h x i = h y i := by
  classical
  suffices H : ∀ s : Finset (Fin n), ∀ x y : State n, (∀ j ∉ s, x j = y j) →
      (∀ j ∈ s, ¬ Dep h i j) → h x i = h y i by
    intro x y hxy
    refine H (univ.filter (fun j => ¬ Dep h i j)) x y ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and, not_not] at hj
      exact hxy j hj
    · intro j hj; simpa using hj
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y hxy _
    have : x = y := funext fun j => hxy j (by simp)
    rw [this]
  | insert j s hjs ih =>
    intro x y hxy hdep
    let x' := Function.update x j (y j)
    have hx' : h x' i = h x i := by
      by_cases hc : y j = x j
      · simp [x', hc]
      · have : y j = !x j := by cases hx : x j <;> cases hy : y j <;> simp_all
        simp only [x', this]
        exact eval_flip_of_not_dep (hdep j (mem_insert_self j s)) x
    rw [← hx']
    apply ih
    · intro k hk
      by_cases hkj : k = j
      · subst hkj; simp [x']
      · simp only [x', Function.update_of_ne hkj]
        exact hxy k (by simp [hkj, hk])
    · intro k hk; exact hdep k (mem_insert_of_mem hk)

/-- Flipping coordinate `i`. -/
def flip {n : ℕ} (i : Fin n) (y : State n) : State n := Function.update y i (!y i)

theorem flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flip i) := by
  intro y; funext k
  by_cases hk : k = i
  · subst hk; simp [flip]
  · simp [flip, Function.update_of_ne hk]

theorem flip_apply_self {n : ℕ} (i : Fin n) (y : State n) : flip i y i = !y i := by
  simp [flip]

/-- Counting through the flip bijection. -/
theorem card_filter_flip {n : ℕ} (i : Fin n) (P : State n → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter (fun y => P (flip i y))).card := by
  classical
  let σ := (flip_involutive i).toPerm
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (σ.subtypeEquiv (fun y => by
    simp [σ, Function.Involutive.toPerm]))).symm

theorem card_coord_true {n : ℕ} (i : Fin n) :
    (univ.filter (fun y : State n => y i = true)).card = 2 ^ (n - 1) := by
  classical
  have h1 := card_filter_flip i (fun y : State n => y i = true)
  simp only [flip_apply_self, Bool.not_eq_true'] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (State n)))
    (fun y => y i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h2
  have hn : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ]; congr 1; have := i.2; omega
  omega

/-- **Cut lemma** (Prop. 2.1 (⇒) for `d = 2`), in the coordinates of `h`. -/
theorem cut_lemma {n : ℕ} (hn : 3 ≤ n) (h : State n → State n) (i : Fin n)
    (hdeg : inDeg h i ≤ 2) :
    let a := (univ.filter (fun y : State n => y i = true ∧ h y i = false)).card
    let b := (univ.filter (fun y : State n => y i = false ∧ h y i = true)).card
    (2 ^ (n - 2) ∣ a ∧ 2 ^ (n - 2) ∣ b) ∨ (a + b = 2 ^ (n - 1) ∧ 2 ^ (n - 3) ∣ b) := by
  classical
  intro a b
  set J₀ := univ.filter (fun j => Dep h i j) with hJ₀
  have hJ₀card : J₀.card ≤ 2 := by
    simpa [Formal.Problems.DeltaMinIndegree.inDeg, hJ₀] using hdeg
  have agree : ∀ x y : State n, (∀ j ∈ J₀, x j = y j) → h x i = h y i := by
    intro x y hxy
    exact eval_eq_of_agree h i x y (fun j hj => hxy j (by simp [hJ₀, hj]))
  by_cases hi : i ∈ J₀
  · left
    have hd : 2 ^ (n - 2) ∣ 2 ^ (n - J₀.card) := pow_dvd_pow 2 (by omega)
    constructor
    · refine hd.trans (card_dvd_of_depends J₀ _ ?_)
      intro x y hxy
      rw [hxy i hi, agree x y hxy]
    · refine hd.trans (card_dvd_of_depends J₀ _ ?_)
      intro x y hxy
      rw [hxy i hi, agree x y hxy]
  · right
    have hiJ : ¬ Dep h i i := by simpa [hJ₀] using hi
    constructor
    · -- `b = #{y i ∧ h y i}` through the flip at `i`
      have hb : b = (univ.filter (fun y : State n => y i = true ∧ h y i = true)).card := by
        show (univ.filter _).card = _
        rw [card_filter_flip i]
        congr 1
        apply filter_congr
        intro y _
        have : h (flip i y) i = h y i := eval_flip_of_not_dep hiJ y
        rw [flip_apply_self, this]
        cases y i <;> simp
      rw [hb, ← card_coord_true i, ← card_union_of_disjoint]
      · congr 1
        ext y
        simp only [mem_union, mem_filter, mem_univ, true_and]
        cases h y i <;> simp
      · rw [disjoint_filter]
        intro y _ h1 h2
        rw [h1.2] at h2; simp at h2
    · have hd : 2 ^ (n - 3) ∣ 2 ^ (n - (insert i J₀).card) := by
        apply pow_dvd_pow 2
        have := card_insert_le i J₀
        omega
      refine hd.trans (card_dvd_of_depends (insert i J₀) _ ?_)
      intro x y hxy
      rw [hxy i (mem_insert_self _ _),
        agree x y (fun j hj => hxy j (mem_insert_of_mem hj))]

end Formal.Proofs.DeltaMinIndegree
