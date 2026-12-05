import Formal.Proofs.DeltaCut

/-!
# M2–M3: the lower bound (Theorem 4.1, legs of lengths `H-1` and `1`)

The map on `{0, …, 2H-1}` (with `H = 2^(n-1)`) is `legF H`:
`0 ↦ 0`, `k ↦ k-1` for `1 ≤ k ≤ H-1`, `H ↦ 0`, `k ↦ k` for `k > H`.
The telescoping of M2 is done through sums: `α - β = χ(H-1) + χ(H) - 2χ(0)`.
-/

namespace Formal.Proofs.DeltaMinIndegree

local notation "State" => Formal.Problems.DeltaMinIndegree.State
local notation "inDeg" => Formal.Problems.DeltaMinIndegree.inDeg
local notation "conj" => Formal.Problems.DeltaMinIndegree.conj

open Finset

/-- The example map on `ℕ` (used on `{0, …, 2H-1}`). -/
def legF (H k : ℕ) : ℕ := if k = 0 then 0 else if k < H then k - 1 else if k = H then 0 else k

theorem legF_le (H k : ℕ) : legF H k ≤ k := by unfold legF; split_ifs <;> omega

/-- Splitting `range (2H)` into `{0}`, `[1, H-1]`, `{H}`, `[H+1, 2H-1]`. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (H : ℕ) (hH : 1 ≤ H) :
    ∑ k ∈ range (2 * H), g k =
      g 0 + ∑ y ∈ range (H - 1), g (1 + y) + g H + ∑ y ∈ range (H - 1), g (H + 1 + y) := by
  have e : 2 * H = ((1 + (H - 1)) + 1) + (H - 1) := by omega
  have e2 : 1 + (H - 1) = H := by omega
  rw [e, sum_range_add, sum_range_add, sum_range_add, sum_range_one, sum_range_one]
  simp only [e2, add_zero]

theorem bool_eq_not_of_ne : ∀ a b : Bool, a ≠ b → a = !b := by decide

/-- Arithmetic endgame of Theorem 4.1. -/
theorem lower_arith (q α β : ℕ) (hq : 2 ≤ q) (h1 : 1 ≤ α + β) (h2 : α + β ≤ 4 * q)
    (hΔ : α ≤ β + 2 ∧ β ≤ α + 2) (hfull : α + β = 4 * q → (α = β + 2 ∨ β = α + 2)) :
    ¬ ((2 * q ∣ α ∧ 2 * q ∣ β) ∨ (α + β = 4 * q ∧ q ∣ β)) := by
  rintro (⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨hs, ⟨m, rfl⟩⟩)
  · have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · have : 2 * q * (a + 1) ≤ 2 * q * b := Nat.mul_le_mul_left _ h
        nlinarith
      · exact h
      · have : 2 * q * (b + 1) ≤ 2 * q * a := Nat.mul_le_mul_left _ h
        nlinarith
    subst hab
    have ha1 : a = 1 := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · simp at h1
        · rfl
      · nlinarith
    subst ha1
    rcases hfull (by ring) with h | h <;> omega
  · rcases hfull hs with h | h
    · -- `α = β + 2`, so `2qm = 4q - 2`
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m <;> omega
      · have : q * 2 ≤ q * m := Nat.mul_le_mul_left _ hm
        omega
    · rcases Nat.lt_or_ge m 3 with hm | hm
      · interval_cases m <;> omega
      · have : q * 3 ≤ q * m := Nat.mul_le_mul_left _ hm
        omega

/-- **Core of Theorem 4.1** for the map `legF H` on `{0, …, 2H-1}`, `H = 4q`, `q ≥ 2`:
no balanced `C` satisfies (A) or (B). -/
theorem lower_core (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Bool)
    (hC : ((range (2 * (4 * q))).filter (fun k => c k = true)).card = 4 * q) :
    ¬ ((2 * q ∣ ((range (2 * (4 * q))).filter
            (fun k => c k = true ∧ c (legF (4 * q) k) = false)).card ∧
        2 * q ∣ ((range (2 * (4 * q))).filter
            (fun k => c k = false ∧ c (legF (4 * q) k) = true)).card) ∨
       (((range (2 * (4 * q))).filter
            (fun k => c k = true ∧ c (legF (4 * q) k) = false)).card +
        ((range (2 * (4 * q))).filter
            (fun k => c k = false ∧ c (legF (4 * q) k) = true)).card = 4 * q ∧
        q ∣ ((range (2 * (4 * q))).filter
            (fun k => c k = false ∧ c (legF (4 * q) k) = true)).card)) := by
  set H := 4 * q with hH
  set F := legF H with hF
  set α := ((range (2 * H)).filter (fun k => c k = true ∧ c (F k) = false)).card with hα
  set β := ((range (2 * H)).filter (fun k => c k = false ∧ c (F k) = true)).card with hβ
  have hH1 : 1 ≤ H := by omega
  have F0 : F 0 = 0 := by simp [hF, legF]
  have F1 : ∀ y, y < H - 1 → F (1 + y) = y := by
    intro y hy; simp only [hF, legF]; split_ifs <;> omega
  have FH : F H = 0 := by simp only [hF, legF]; split_ifs <;> omega
  have F2 : ∀ y, F (H + 1 + y) = H + 1 + y := by
    intro y; simp only [hF, legF]; split_ifs <;> omega
  -- indicators
  set x : ℕ → ℕ := fun k => if c k = true then 1 else 0 with hx
  have hx1 : ∀ k, x k ≤ 1 := by intro k; simp only [hx]; split_ifs <;> omega
  have hCs : ∑ k ∈ range (2 * H), x k = H := by rw [card_filter] at hC; exact hC
  have hαs : α = ∑ k ∈ range (2 * H), (if c k = true ∧ c (F k) = false then 1 else 0) :=
    card_filter _ _
  have hβs : β = ∑ k ∈ range (2 * H), (if c k = false ∧ c (F k) = true then 1 else 0) :=
    card_filter _ _
  -- M2: `α - β = χ(H-1) + χ(H) - 2χ(0)`
  have hdiff : (α : ℤ) - β = x (H - 1) + x H - 2 * x 0 := by
    have : (α : ℤ) - β = ∑ k ∈ range (2 * H), ((x k : ℤ) - x (F k)) := by
      rw [hαs, hβs, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun k _ => ?_)
      simp only [hx]
      cases c k <;> cases c (F k) <;> simp
    rw [this, sum_split _ H hH1, F0, FH]
    have t1 : ∑ y ∈ range (H - 1), ((x (1 + y) : ℤ) - x (F (1 + y))) = x (H - 1) - x 0 := by
      rw [← sum_range_sub (fun y => (x y : ℤ))]
      refine sum_congr rfl (fun y hy => ?_)
      rw [F1 y (mem_range.1 hy), add_comm 1 y]
    have t2 : ∑ y ∈ range (H - 1), ((x (H + 1 + y) : ℤ) - x (F (H + 1 + y))) = 0 := by
      refine sum_eq_zero (fun y _ => ?_)
      rw [F2]; ring
    rw [t1, t2]; ring
  -- crossing arcs
  set G : ℕ → ℕ := fun y => if c (y + 1) = c y then 0 else 1 with hG
  have hG1 : ∀ y, G y ≤ 1 := by intro y; simp only [hG]; split_ifs <;> omega
  set gH : ℕ := if c H = c 0 then 0 else 1 with hgH
  have hsum : α + β = ∑ y ∈ range (H - 1), G y + gH := by
    have : α + β = ∑ k ∈ range (2 * H), (if c k = c (F k) then 0 else 1) := by
      rw [hαs, hβs, ← sum_add_distrib]
      refine sum_congr rfl (fun k _ => ?_)
      cases c k <;> cases c (F k) <;> simp
    rw [this, sum_split _ H hH1, F0, FH]
    have t2 : ∑ y ∈ range (H - 1), (if c (H + 1 + y) = c (F (H + 1 + y)) then 0 else 1) = 0 :=
      sum_eq_zero (fun y _ => by rw [F2]; simp)
    have t1 : ∑ y ∈ range (H - 1), (if c (1 + y) = c (F (1 + y)) then 0 else 1) =
        ∑ y ∈ range (H - 1), G y :=
      sum_congr rfl (fun y hy => by rw [F1 y (mem_range.1 hy), add_comm 1 y])
    rw [t1, t2]
    simp [hgH]
  have hGsum : ∑ y ∈ range (H - 1), G y ≤ H - 1 := by
    calc ∑ y ∈ range (H - 1), G y ≤ ∑ y ∈ range (H - 1), 1 := sum_le_sum (fun y _ => hG1 y)
      _ = H - 1 := by simp
  have hgH1 : gH ≤ 1 := by simp only [hgH]; split_ifs <;> omega
  have hs_le : α + β ≤ H := by omega
  -- `α + β ≥ 1`: otherwise `χ` is constant on the component `{0, …, H}`
  have hs_pos : 1 ≤ α + β := by
    by_contra hcon
    have h0 : ∑ y ∈ range (H - 1), G y + gH = 0 := by omega
    have hGz : ∀ y ∈ range (H - 1), G y = 0 := (sum_eq_zero_iff.1 (by omega))
    have hgHz : gH = 0 := by omega
    have hcH : c H = c 0 := by
      by_contra hne; simp only [hgH, if_neg hne] at hgHz; omega
    have const : ∀ y, y ≤ H - 1 → c y = c 0 := by
      intro y
      induction y with
      | zero => intro _; rfl
      | succ y ih =>
        intro hy
        have := hGz y (mem_range.2 (by omega))
        simp only [hG] at this
        split_ifs at this with hc
        rw [hc, ih (by omega)]
    rw [sum_split _ H hH1] at hCs
    have hfirst : ∑ y ∈ range (H - 1), x (1 + y) = (H - 1) * x 0 := by
      rw [sum_congr rfl (fun y hy => by
        rw [show x (1 + y) = x 0 by simp only [hx, const (1 + y) (by simp at hy; omega)]]),
        sum_const, card_range, smul_eq_mul]
    have hxH : x H = x 0 := by simp only [hx, hcH]
    have hlast : ∑ y ∈ range (H - 1), x (H + 1 + y) ≤ H - 1 := by
      calc ∑ y ∈ range (H - 1), x (H + 1 + y) ≤ ∑ y ∈ range (H - 1), 1 :=
            sum_le_sum (fun y _ => hx1 _)
        _ = H - 1 := by simp
    rw [hfirst, hxH] at hCs
    have : x 0 = 0 ∨ x 0 = 1 := by have := hx1 0; omega
    rcases this with h | h
    · rw [h] at hCs; simp at hCs; omega
    · rw [h] at hCs; omega
  -- if every non-loop arc crosses, `χ` alternates, and `α - β = ±2`
  have hfull : α + β = H → (α = β + 2 ∨ β = α + 2) := by
    intro hs
    have hgH1' : gH = 1 := by omega
    have hGfull : ∀ y ∈ range (H - 1), G y = 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy, hy1⟩ := hcon
      have : ∑ y ∈ range (H - 1), G y < ∑ y ∈ range (H - 1), 1 :=
        sum_lt_sum (fun y _ => hG1 y) ⟨y, hy, by have := hG1 y; omega⟩
      simp at this
      omega
    have hcH : c H = !c 0 := by
      apply bool_eq_not_of_ne
      intro he; simp only [hgH, if_pos he] at hgH1'; omega
    have alt : ∀ y, y ≤ H - 1 → c y = (if y % 2 = 0 then c 0 else !c 0) := by
      intro y
      induction y with
      | zero => intro _; simp
      | succ y ih =>
        intro hy
        have h1 := ih (by omega)
        have h2 : c (y + 1) ≠ c y := by
          have := hGfull y (mem_range.2 (by omega))
          simp only [hG] at this
          intro he; rw [if_pos he] at this; omega
        have h3 := bool_eq_not_of_ne _ _ h2
        by_cases hp : y % 2 = 0
        · rw [if_neg (by omega), h3, h1, if_pos hp]
        · rw [if_pos (by omega), h3, h1, if_neg hp, Bool.not_not]
    have hcH1 : c (H - 1) = !c 0 := by
      rw [alt (H - 1) le_rfl, if_neg (by omega)]
    have hd := hdiff
    simp only [hx, hcH1, hcH] at hd
    cases h0 : c 0 <;> simp [h0] at hd <;> omega
  have hΔ : α ≤ β + 2 ∧ β ≤ α + 2 := by
    have := hx1 (H - 1); have := hx1 H; have := hx1 0
    constructor <;> omega
  exact lower_arith q α β hq hs_pos hs_le hΔ hfull

/-- Counting states through an equivalence with `Fin N`, as a count over `range N`. -/
theorem card_transfer {α : Type*} [Fintype α] {N : ℕ} (g : α ≃ Fin N) (Q : α → Prop)
    [DecidablePred Q] (R : ℕ → Prop) [DecidablePred R]
    (hQR : ∀ k (hk : k < N), Q (g.symm ⟨k, hk⟩) ↔ R k) :
    (univ.filter Q).card = ((range N).filter R).card := by
  refine card_bij (fun z _ => (g z : ℕ)) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    refine ⟨mem_range.2 (g z).2, ?_⟩
    have := hQR (g z) (g z).2
    simp only [Fin.eta, Equiv.symm_apply_apply] at this
    exact this.1 hz
  · intro a _ b _ h
    exact g.injective (Fin.ext h)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    refine ⟨g.symm ⟨k, hk.1⟩, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (hQR k hk.1).2 hk.2

/-- **M3: the lower bound**, part (b) of `MainStatement`. -/
theorem lower_bound (n : ℕ) (hn : 4 ≤ n) :
    ∃ f : State n → State n, ∀ π : Equiv.Perm (State n), ∀ i : Fin n,
      3 ≤ inDeg (conj π f) i := by
  classical
  obtain ⟨q, hq3⟩ : ∃ q, q = 2 ^ (n - 3) := ⟨_, rfl⟩
  have hq : 2 ≤ q := by
    rw [hq3]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (n - 2) = 2 * q := by
    rw [hq3, show n - 2 = (n - 3) + 1 by omega, pow_succ]; ring
  have e1 : 2 ^ (n - 1) = 4 * q := by
    rw [hq3, show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have e0 : 2 ^ n = 2 * (4 * q) := by
    rw [hq3, show n = (n - 3) + 3 by omega, pow_add]
    simp only [show n - 3 + 3 - 3 = n - 3 by omega]; ring
  have hcard : Fintype.card (State n) = 2 ^ n := by simp
  let e : State n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  have hFlt : ∀ k, k < 2 ^ n → legF (4 * q) k < 2 ^ n :=
    fun k hk => lt_of_le_of_lt (legF_le _ _) hk
  refine ⟨fun z => e.symm ⟨legF (4 * q) (e z), hFlt _ (e z).2⟩, ?_⟩
  intro π i
  by_contra hlt
  have hdeg : inDeg (conj π (fun z => e.symm ⟨legF (4 * q) (e z), hFlt _ (e z).2⟩)) i ≤ 2 := by
    omega
  have hcut := cut_lemma (by omega) _ i hdeg
  dsimp only at hcut
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Bool, ∀ k (hk : k < 2 ^ n), c k = π (e.symm ⟨k, hk⟩) i :=
    ⟨fun k => if hk : k < 2 ^ n then π (e.symm ⟨k, hk⟩) i else false,
      fun k hk => by simp [hk]⟩
  let g : State n ≃ Fin (2 ^ n) := π.symm.trans e
  have ha := card_transfer g
    (fun y => y i = true ∧
      conj π (fun z => e.symm ⟨legF (4 * q) (e z), hFlt _ (e z).2⟩) y i = false)
    (fun k => c k = true ∧ c (legF (4 * q) k) = false) (fun k hk => by
      simp only [g, Equiv.symm_trans_apply, Equiv.symm_symm,
        Formal.Problems.DeltaMinIndegree.conj, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
      rw [hc k hk, hc _ (hFlt k hk)])
  have hb := card_transfer g
    (fun y => y i = false ∧
      conj π (fun z => e.symm ⟨legF (4 * q) (e z), hFlt _ (e z).2⟩) y i = true)
    (fun k => c k = false ∧ c (legF (4 * q) k) = true) (fun k hk => by
      simp only [g, Equiv.symm_trans_apply, Equiv.symm_symm,
        Formal.Problems.DeltaMinIndegree.conj, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
      rw [hc k hk, hc _ (hFlt k hk)])
  have hC := card_transfer g (fun y => y i = true) (fun k => c k = true) (fun k hk => by
      simp only [g, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [hc k hk])
  rw [card_coord_true i, e1] at hC
  rw [ha, hb, e1, e2, hq3.symm] at hcut
  rw [e0] at hC hcut
  exact lower_core q hq c hC.symm hcut

end Formal.Proofs.DeltaMinIndegree
