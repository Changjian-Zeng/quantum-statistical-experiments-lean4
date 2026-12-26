import BlockDiagMemory.TwoPlusOneUpperBound
import BlockDiagMemory.ChoiPositiveFloor

/-!
# Coherent Three-Dimensional Quantum Memory Achievability and Strict Separation

This module proves that for the explicit faithful three-dimensional quantum experiments
`sepSourceX = (A, B)` and `sepTargetY = (C, D)` at scale `R = 2^100`, exact zero-error
`n → n` state-pair conversion is achievable via a single coherent three-dimensional quantum memory
`Matrix (Fin 3) (Fin 3) ℂ` for all sufficiently large blocklengths `n`:

1. **Typical Truncation and Multinomial Tail Bounds**:
   * Retained eigenbasis sets `keepA n = groupA0 n ∪ groupA1 n` and `keepB n` with discarded
     tail trace mass at most `τ_n = 2^n * R^{-10000 n}` and group-1 relative weight
     `w_n ≤ 2^n * R^{-5.5 n} / (1 - τ_n)`;
   * Cross-overlap bounds `‖(U_X^{\otimes n}) x y‖^2 ≤ R^{-2.61 n}` on `groupA0 n × keepB n`
     and `≤ R^{-0.98 n}` on `groupA1 n × keepB n`.
2. **Gram Perturbation Isometric Encoding into `Fin 3`**:
   * Coherent three-level signal states `e₀, e₁, f ∈ ℂ^3` with squared overlaps `R^{-2.54 n}`
     and `R^{-0.92 n}`, normalized cross-ratio Frobenius norm squared `≤ (9 / 64)^n < 1`,
     explicit joint Gram-matching environment vectors, and extension to a genuine `CPTPMap`
     encoder `ℰ_n : CPTPMap (Fin n → Fin 3) (Fin 3)`.
3. **Uhlmann Purification Alignment Decoding and Choi Positive-Floor Zero-Error Correction**:
   * Depolarizing-padded target states with weight `ζ_n = R^{-1001 n}` yielding Choi floor
     `c₀ = ζ_n / 3^n`, squared root-fidelity lower bounds `F(S₀, T)^2 > 2 R^{-2.54 n}` and
     `F(S₁, T)^2 > 2 R^{-0.92 n}`, four-block isometric Uhlmann decoder `Λ_n`, biorthogonal
     diagonal readout operators `(L₀, L₁)` bounded by `±2 I_3`, and exact zero-error correction
     `𝒟_n` via `choi_positive_floor_two_state_correction_of_psd_diff`.
4. **Strict Separation Between Coherent `M_3(ℂ)` and Direct-Sum `M_2(ℂ) ⊕ M_1(ℂ)` Memory**:
   * Combines `Q_3(sepSourceX → sepTargetY) ≥ 1` with `two_plus_one_finitary_rate_lt_82` and
     `two_plus_one_asymptotic_rate_lt` (`< 41 / 50 = 0.82`) on the exact same faithful 3D pair.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate
open scoped MatrixOrder ComplexOrder Kronecker

section ClassicalEncoding
open Classical

/-! ## 1. Tensor-Power Spectral Decomposition and Multinomial Tail Bounds -/

/-- Tensor power of a real-valued diagonal matrix is diagonal with product entries. -/
lemma tensorPowerMat_diagonal_real {idx : Type*} [DecidableEq idx]
    (d : idx → ℝ) (n : ℕ) :
    tensorPowerMat (diagonal (fun i => (d i : ℂ))) n =
      diagonal (fun x : Fin n → idx => ((∏ t : Fin n, d (x t) : ℝ) : ℂ)) := by
  ext x y
  rw [tensorPowerMat_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_prod]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    obtain ⟨t, ht⟩ : ∃ t : Fin n, x t ≠ y t := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)

/-- Tensor power of a unitary matrix belongs to the unitary group on `Fin n → idx`. -/
lemma tensorPowerMat_mem_unitaryGroup {idx : Type*} [Fintype idx] [DecidableEq idx]
    {U : Matrix idx idx ℂ} (hU : U ∈ Matrix.unitaryGroup idx ℂ) (n : ℕ) :
    tensorPowerMat U n ∈ Matrix.unitaryGroup (Fin n → idx) ℂ := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [Matrix.mem_unitaryGroup_iff']
  change (tensorPowerMat U n)ᴴ * tensorPowerMat U n = 1
  rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hUU, tensorPowerMat_one]

/-- Tensor power of a unitarily diagonalized matrix `U * diagonal d * Uᴴ`. -/
lemma tensorPowerMat_unitary_diag {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M U : Matrix idx idx ℂ} (d : idx → ℝ)
    (hspec : M = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (n : ℕ) :
    tensorPowerMat M n =
      tensorPowerMat U n *
        diagonal (fun x : Fin n → idx => ((∏ t : Fin n, d (x t) : ℝ) : ℂ)) *
        (tensorPowerMat U n)ᴴ := by
  rw [hspec, ← tensorPowerMat_mul, ← tensorPowerMat_mul,
    tensorPowerMat_diagonal_real, tensorPowerMat_conjTranspose]

/-- Universal multinomial tail upper bound: for any probability vector `p : Fin 3 → ℝ`
(`p ≥ 0`, `∑ p = 1`), any predicate `bad : Fin 3 → Prop` with `∑_{bad i} p i ≤ η`,
`0 < η ≤ 1`, and any threshold `m : ℝ`, the total product weight of words `x : Fin n → Fin 3`
having strictly more than `m` bad positions is at most `2^n * η^m`. -/
lemma multinomial_bad_count_tail_le {n : ℕ} {p : Fin 3 → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 3, p i = 1)
    (bad : Fin 3 → Prop) [DecidablePred bad]
    {η : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hbad_le : ∑ i ∈ Finset.univ.filter bad, p i ≤ η) (m : ℝ) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → Fin 3 => m < ((Finset.univ.filter (fun t => bad (x t))).card : ℝ)),
      (∏ t : Fin n, p (x t)) ≤ (2 : ℝ) ^ n * η ^ m := by
  let badSet : (Fin n → Fin 3) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun t => bad (x t))
  let q : ℝ := ∑ i ∈ Finset.univ.filter bad, p i
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun i _ => hp_nn i
  -- For each fixed subset `S : Finset (Fin n)`, words with `badSet x = S` have total mass `≤ q^|S|`:
  have hfiber_le : ∀ S : Finset (Fin n),
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
        (∏ t : Fin n, p (x t)) ≤ q ^ S.card := by
    intro S
    let f : Fin n → Fin 3 → ℝ := fun t i => if t ∈ S then (if bad i then p i else 0) else p i
    have hf_nn : ∀ t i, 0 ≤ f t i := by
      intro t i; dsimp only [f]
      split_ifs <;> [exact hp_nn i; exact le_rfl; exact hp_nn i]
    have hf_eq_on : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
        (∏ t : Fin n, p (x t)) = ∏ t : Fin n, f t (x t) := by
      intro x hx
      have hxS : badSet x = S := (Finset.mem_filter.mp hx).2
      refine Finset.prod_congr rfl fun t _ => ?_
      dsimp only [f]
      by_cases ht : t ∈ S
      · have hbt : bad (x t) := by
          have : t ∈ badSet x := hxS ▸ ht
          exact (Finset.mem_filter.mp this).2
        simp [ht, hbt]
      · simp [ht]
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
            (∏ t : Fin n, p (x t))
        = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
            (∏ t : Fin n, f t (x t)) := Finset.sum_congr rfl hf_eq_on
      _ ≤ ∑ x : Fin n → Fin 3, ∏ t : Fin n, f t (x t) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Finset.prod_nonneg fun t _ => hf_nn t (x t)
      _ = ∏ t : Fin n, ∑ i : Fin 3, f t i := (Fintype.prod_sum f).symm
      _ = q ^ S.card := by
          have hfactor_t : ∀ t : Fin n, (∑ i : Fin 3, f t i) = if t ∈ S then q else 1 := by
            intro t; dsimp only [f]
            by_cases ht : t ∈ S
            · simp only [ht, ↓reduceIte]
              rw [← Finset.sum_filter]
            · simp only [ht, ↓reduceIte, hp_sum]
          simp_rw [hfactor_t]
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.prod_const]
  -- Decompose the tail sum fiberwise over `S = badSet x` with `m < S.card`:
  let bigS : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => m < (S.card : ℝ))
  have hpart :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => m < ((badSet x).card : ℝ)),
        (∏ t : Fin n, p (x t)) =
      ∑ S ∈ bigS, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
        (∏ t : Fin n, p (x t)) := by
    have hbij := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : Fin n → Fin 3 => m < ((badSet x).card : ℝ)))
      (t := bigS) (g := badSet)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun x => ∏ t : Fin n, p (x t))
    rw [← hbij]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSm : m < (S.card : ℝ) := (Finset.mem_filter.mp hS).2
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨h2 ▸ hSm, h2⟩⟩
  change ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => m < ((badSet x).card : ℝ)),
      (∏ t : Fin n, p (x t)) ≤ _
  rw [hpart]
  calc ∑ S ∈ bigS, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
          (∏ t : Fin n, p (x t))
      ≤ ∑ S ∈ bigS, η ^ m := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSm : m ≤ (S.card : ℝ) := le_of_lt (Finset.mem_filter.mp hS).2
        calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 3 => badSet x = S),
                (∏ t : Fin n, p (x t))
            ≤ q ^ S.card := hfiber_le S
          _ ≤ η ^ S.card := pow_le_pow_left₀ hq_nn hbad_le S.card
          _ = η ^ (S.card : ℝ) := (Real.rpow_natCast η S.card).symm
          _ ≤ η ^ m := Real.rpow_le_rpow_of_exponent_ge hη_pos hη_le1 hSm
    _ = (bigS.card : ℝ) * η ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * η ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hη_pos) m)
        have hcard : bigS.card ≤ 2 ^ n := by
          calc bigS.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
                Finset.card_le_univ bigS
            _ = 2 ^ n := by simp [Fintype.card_finset, Fintype.card_fin]
        exact_mod_cast hcard

/-- Symbol occurrence count `|{t | x t = c}|` in an `n`-letter word `x : Fin n → Fin 3`. -/
def countSym {n : ℕ} (c : Fin 3) (x : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => x t = c)).card

/-- Non-zero symbol count `|{t | y t ≠ 0}|` in an `n`-letter word `y : Fin n → Fin 3`. -/
def countNonzero {n : ℕ} (y : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => y t ≠ 0)).card

/-- Retained eigenbasis set `T_A` (`countSym 2 x ≤ 0.01 n`), split into `groupA0` (`≤ 0.11 n`)
and `groupA1` (`> 0.11 n`), and retained eigenbasis set `T_B` (`countNonzero y ≤ 0.01 n`). -/
def keepA (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun x => (countSym 2 x : ℝ) ≤ 0.01 * (n : ℝ))

def groupA0 (n : ℕ) : Finset (Fin n → Fin 3) :=
  (keepA n).filter (fun x => (countSym 1 x : ℝ) ≤ 0.11 * (n : ℝ))

def groupA1 (n : ℕ) : Finset (Fin n → Fin 3) :=
  (keepA n).filter (fun x => 0.11 * (n : ℝ) < (countSym 1 x : ℝ))

def keepB (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun y => (countNonzero y : ℝ) ≤ 0.01 * (n : ℝ))

lemma groupA0_disjoint_groupA1 (n : ℕ) : Disjoint (groupA0 n) (groupA1 n) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  have hle := (Finset.mem_filter.mp h0).2
  have hgt := (Finset.mem_filter.mp h1).2
  linarith

lemma groupA0_union_groupA1 (n : ℕ) : groupA0 n ∪ groupA1 n = keepA n := by
  ext x
  simp only [Finset.mem_union, groupA0, groupA1, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases le_or_gt (countSym 1 x : ℝ) (0.11 * (n : ℝ)) with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, hgt⟩

/-- Discarded tail bound scale `τ_n = 2^n * R^{-10000 n}`. -/
def cohTailBound (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * sepBaseR ^ (-10000 * (n : ℝ))

/-- Eigenvalue probability distribution of `sepSourceX.state0 = sepDiagState 50 (10^6)`. -/
def sepSourceDiagProb : Fin 3 → ℝ :=
  ![1 - sepBaseR ^ (-50 : ℝ) - sepBaseR ^ (-1000000 : ℝ),
    sepBaseR ^ (-50 : ℝ),
    sepBaseR ^ (-1000000 : ℝ)]

/-- Eigenvalue probability distribution of `sepSourceX.state1 = sepTiltedState 3 1 (10^6)`. -/
def sepSourceTiltedProb : Fin 3 → ℝ :=
  ![1 - (2 / 3) * sepBaseR ^ (-1000000 : ℝ),
    sepBaseR ^ (-1000000 : ℝ) / 3,
    sepBaseR ^ (-1000000 : ℝ) / 3]

lemma sepSourceProb_props :
    (∀ i, 0 ≤ sepSourceDiagProb i) ∧
    (∑ i : Fin 3, sepSourceDiagProb i = 1) ∧
    tensorPowerMat sepSourceX.state0 =
      (fun n => diagonal (fun x : Fin n → Fin 3 =>
        ((∏ t : Fin n, sepSourceDiagProb (x t) : ℝ) : ℂ))) ∧
    (∀ i, 0 ≤ sepSourceTiltedProb i) ∧
    (∑ i : Fin 3, sepSourceTiltedProb i = 1) ∧
    (∀ n : ℕ, tensorPowerMat sepSourceX.state1 n =
      tensorPowerMat (sepUnitVecUnitary 3 1) n *
        diagonal (fun y : Fin n → Fin 3 =>
          ((∏ t : Fin n, sepSourceTiltedProb (y t) : ℝ) : ℂ)) *
        (tensorPowerMat (sepUnitVecUnitary 3 1) n)ᴴ) := by
  have hk_eq : ((10 : ℝ) ^ (6 : ℕ)) = 1000000 := by norm_num
  have h50_le : sepBaseR ^ (-50 : ℝ) ≤ 1 / 4 := by
    calc sepBaseR ^ (-50 : ℝ) ≤ sepBaseR ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
      _ = (2 : ℝ) ^ (-100 : ℝ) := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
      _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hk_le : sepBaseR ^ (-1000000 : ℝ) ≤ 1 / 4 := by
    calc sepBaseR ^ (-1000000 : ℝ) ≤ sepBaseR ^ (-50 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
      _ ≤ 1 / 4 := h50_le
  have h50_nn : 0 ≤ sepBaseR ^ (-50 : ℝ) := Real.rpow_nonneg (le_of_lt sepBaseR_pos) _
  have hk_nn : 0 ≤ sepBaseR ^ (-1000000 : ℝ) := Real.rpow_nonneg (le_of_lt sepBaseR_pos) _
  have hA_nn : ∀ i : Fin 3, 0 ≤ sepSourceDiagProb i := by
    intro i; fin_cases i <;>
      simp only [sepSourceDiagProb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · linarith [h50_le, hk_le]
    · exact h50_nn
    · exact hk_nn
  have hA_sum : ∑ i : Fin 3, sepSourceDiagProb i = 1 := by
    simp only [sepSourceDiagProb, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hA_eq : sepSourceX.state0 = diagonal (fun i => (sepSourceDiagProb i : ℂ)) := by
    change sepDiagState 50 (10 ^ 6) = _
    unfold sepDiagState
    rw [hk_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [sepSourceDiagProb, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hB_nn : ∀ i : Fin 3, 0 ≤ sepSourceTiltedProb i := by
    intro i; fin_cases i <;>
      simp only [sepSourceTiltedProb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · linarith [hk_le]
    · linarith [hk_nn]
    · linarith [hk_nn]
  have hB_sum : ∑ i : Fin 3, sepSourceTiltedProb i = 1 := by
    simp only [sepSourceTiltedProb, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hsum_31 : sepBaseR ^ (-3 : ℝ) + sepBaseR ^ (-1 : ℝ) < 1 := by
    have h1 : sepBaseR ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [sepBaseR_rpow_eq_two_rpow]
      calc (2 : ℝ) ^ (100 * (-1 : ℝ)) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 4 := by norm_num
    have h3 : sepBaseR ^ (-3 : ℝ) ≤ 1 / 4 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)) h1
    linarith
  have hB_spec1 : sepSourceX.state1 =
      sepUnitVecUnitary 3 1 * diagonal (fun i => (sepSourceTiltedProb i : ℂ)) *
        (sepUnitVecUnitary 3 1)ᴴ := by
    change sepTiltedState 3 1 (10 ^ 6) = _
    rw [hk_eq, (sepTiltedState_spectral_and_faithful hsum_31 (by norm_num : (0 : ℝ) < 1000000)).1]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [sepSourceTiltedProb, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨hA_nn, hA_sum, ?_, hB_nn, hB_sum, fun n => tensorPowerMat_unitary_diag _ hB_spec1 n⟩
  funext n
  rw [hA_eq, tensorPowerMat_diagonal_real]

/-- The three key multinomial weight bounds for `sepSourceX^{\otimes n}`:
1. Tail mass of `A_n` outside `keepA n` is at most `cohTailBound n = 2^n * R^{-10000 n}`;
2. Tail mass of `B_n` outside `keepB n` is at most `cohTailBound n = 2^n * R^{-10000 n}`;
3. Group-1 mass of `A_n` on `groupA1 n` is at most `2^n * R^{-5.5 n}`. -/
lemma sepSource_tail_and_group1_bounds (n : ℕ) :
    (∑ x ∈ (keepA n)ᶜ, ∏ t : Fin n, sepSourceDiagProb (x t) ≤ cohTailBound n) ∧
    (∑ y ∈ (keepB n)ᶜ, ∏ t : Fin n, sepSourceTiltedProb (y t) ≤ cohTailBound n) ∧
    (∑ x ∈ groupA1 n, ∏ t : Fin n, sepSourceDiagProb (x t) ≤
      (2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) := by
  obtain ⟨hA_nn, hA_sum, _, hB_nn, hB_sum, _⟩ := sepSourceProb_props
  let ηk : ℝ := sepBaseR ^ (-1000000 : ℝ)
  have hηk_pos : 0 < ηk := Real.rpow_pos_of_pos sepBaseR_pos _
  have hηk_le1 : ηk ≤ 1 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one)
      (by norm_num : (-1000000 : ℝ) ≤ 0)) (by rw [Real.rpow_zero])
  have hηk_pow : ηk ^ (0.01 * (n : ℝ)) = sepBaseR ^ (-10000 * (n : ℝ)) := by
    dsimp only [ηk]
    rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · have hcompl : (keepA n)ᶜ = Finset.univ.filter
        (fun x : Fin n → Fin 3 =>
          0.01 * (n : ℝ) < ((Finset.univ.filter (fun t => x t = 2)).card : ℝ)) := by
      ext x
      rw [Finset.mem_compl, keepA, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, countSym, not_le]
    rw [hcompl, cohTailBound, ← hηk_pow]
    refine multinomial_bad_count_tail_le hA_nn hA_sum (fun i => i = 2) hηk_pos hηk_le1 ?_ _
    have hfilt : Finset.univ.filter (fun i : Fin 3 => i = 2) = {2} := by decide
    rw [hfilt, Finset.sum_singleton]
    rfl
  · have hcompl : (keepB n)ᶜ = Finset.univ.filter
        (fun y : Fin n → Fin 3 =>
          0.01 * (n : ℝ) < ((Finset.univ.filter (fun t => y t ≠ 0)).card : ℝ)) := by
      ext y
      rw [Finset.mem_compl, keepB, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, countNonzero, not_le]
    rw [hcompl, cohTailBound, ← hηk_pow]
    refine multinomial_bad_count_tail_le hB_nn hB_sum (fun i => i ≠ 0) hηk_pos hηk_le1 ?_ _
    have hfilt : Finset.univ.filter (fun i : Fin 3 => i ≠ 0) = {1, 2} := by decide
    rw [hfilt, Finset.sum_pair (by decide)]
    simp only [sepSourceTiltedProb, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [ηk]
    linarith
  · have hsub : groupA1 n ⊆ Finset.univ.filter
        (fun x : Fin n → Fin 3 =>
          0.11 * (n : ℝ) < ((Finset.univ.filter (fun t => x t = 1)).card : ℝ)) := by
      intro x hx
      rw [groupA1, Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩
    let η50 : ℝ := sepBaseR ^ (-50 : ℝ)
    have hη50_pos : 0 < η50 := Real.rpow_pos_of_pos sepBaseR_pos _
    have hη50_le1 : η50 ≤ 1 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one)
        (by norm_num : (-50 : ℝ) ≤ 0)) (by rw [Real.rpow_zero])
    have hη50_pow : η50 ^ (0.11 * (n : ℝ)) = sepBaseR ^ (-5.5 * (n : ℝ)) := by
      dsimp only [η50]
      rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      congr 1; ring
    rw [← hη50_pow]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => Finset.prod_nonneg fun t _ => hA_nn (x t))) ?_
    refine multinomial_bad_count_tail_le hA_nn hA_sum (fun i => i = 1) hη50_pos hη50_le1 ?_ _
    have hfilt : Finset.univ.filter (fun i : Fin 3 => i = 1) = {1} := by decide
    rw [hfilt, Finset.sum_singleton]
    rfl

/-- Cross-overlap squared bounds between retained `A_n` and `B_n` eigenvectors:
1. For `x ∈ groupA0 n` and `y ∈ keepB n`, `‖(U_X^{\otimes n}) x y‖^2 ≤ R^{-2.61 n}`;
2. For `x ∈ groupA1 n` and `y ∈ keepB n`, `‖(U_X^{\otimes n}) x y‖^2 ≤ R^{-0.98 n}`. -/
lemma sepSource_cross_overlap_sq_le (n : ℕ) :
    (∀ x ∈ groupA0 n, ∀ y ∈ keepB n,
      ‖tensorPowerMat (sepUnitVecUnitary 3 1) n x y‖ ^ 2 ≤ sepBaseR ^ (-2.61 * (n : ℝ))) ∧
    (∀ x ∈ groupA1 n, ∀ y ∈ keepB n,
      ‖tensorPowerMat (sepUnitVecUnitary 3 1) n x y‖ ^ 2 ≤ sepBaseR ^ (-0.98 * (n : ℝ))) := by
  have hsum_31 : sepBaseR ^ (-3 : ℝ) + sepBaseR ^ (-1 : ℝ) < 1 := by
    have h1 : sepBaseR ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [sepBaseR_rpow_eq_two_rpow]
      calc (2 : ℝ) ^ (100 * (-1 : ℝ)) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 4 := by norm_num
    have h3 : sepBaseR ^ (-3 : ℝ) ≤ 1 / 4 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)) h1
    linarith
  obtain ⟨_, hU_mem, hcol0, _⟩ := sepUnitVec_and_unitary_props hsum_31
  let UX := sepUnitVecUnitary 3 1
  have hU_mul : UXᴴ * UX = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hentry_le1 : ∀ i j : Fin 3, ‖UX i j‖ ^ 2 ≤ 1 := by
    intro i j
    have hcol : ∑ k : Fin 3, ‖UX k j‖ ^ 2 = 1 := by
      have h := congr_fun (congr_fun hU_mul j) j
      have hdot : star (fun k => UX k j) ⬝ᵥ (fun k => UX k j) = 1 := by
        simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      rw [star_dotProduct_self_eq_sum_norm_sq] at hdot
      exact_mod_cast hdot
    rw [← hcol]
    exact Finset.single_le_sum (f := fun k : Fin 3 => ‖UX k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h00_sq : ‖UX 0 0‖ ^ 2 = sepBaseR ^ (-3 : ℝ) := by
    dsimp only [UX]; rw [hcol0 0]
    simp only [sepUnitVec, Fin.isValue, Matrix.cons_val_zero, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    norm_num
  have h10_sq : ‖UX 1 0‖ ^ 2 = sepBaseR ^ (-1 : ℝ) := by
    dsimp only [UX]; rw [hcol0 1]
    simp only [sepUnitVec, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    norm_num
  have h_not2_0 : ∀ i : Fin 3, i ≠ 2 → ‖UX i 0‖ ^ 2 ≤ sepBaseR ^ (-1 : ℝ) := by
    intro i hi
    fin_cases i
    · change ‖UX 0 0‖ ^ 2 ≤ _; rw [h00_sq]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
    · change ‖UX 1 0‖ ^ 2 ≤ _; rw [h10_sq]
    · exact False.elim (hi rfl)
  have hfin_prod_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ),
      (∀ t ∈ s, 0 ≤ f t) → (∀ t ∈ s, f t ≤ g t) → ∏ t ∈ s, f t ≤ ∏ t ∈ s, g t := by
    intro ι _ s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfga := hfg a (Finset.mem_insert_self a s)
      have hfs : ∀ t ∈ s, 0 ≤ f t := fun t ht => hf t (Finset.mem_insert_of_mem ht)
      have hfgs : ∀ t ∈ s, f t ≤ g t := fun t ht => hfg t (Finset.mem_insert_of_mem ht)
      exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (le_trans hfa hfga)
  -- Helper bounding `∏ t, ‖UX (x t) (y t)‖^2` on a good position subset `G`:
  have hprod_bound : ∀ (x y : Fin n → Fin 3) (G : Finset (Fin n)) (α : ℝ),
      0 < α →
      (∀ t ∈ G, ‖UX (x t) (y t)‖ ^ 2 ≤ sepBaseR ^ (-α)) →
      ‖tensorPowerMat UX n x y‖ ^ 2 ≤ sepBaseR ^ (-α * (G.card : ℝ)) := by
    intro x y G α _ hG
    rw [tensorPowerMat_apply, norm_prod, ← Finset.prod_pow]
    calc ∏ t : Fin n, ‖UX (x t) (y t)‖ ^ 2
        ≤ ∏ t ∈ G, ‖UX (x t) (y t)‖ ^ 2 := by
          rw [← Finset.prod_sdiff (Finset.subset_univ G)]
          have hrest : ∏ t ∈ Finset.univ \ G, ‖UX (x t) (y t)‖ ^ 2 ≤ 1 := by
            calc ∏ t ∈ Finset.univ \ G, ‖UX (x t) (y t)‖ ^ 2
                ≤ ∏ _t ∈ Finset.univ \ G, (1 : ℝ) :=
                  hfin_prod_le _ _ _ (fun t _ => sq_nonneg _) (fun t _ => hentry_le1 _ _)
              _ = 1 := Finset.prod_const_one
          calc (∏ t ∈ Finset.univ \ G, ‖UX (x t) (y t)‖ ^ 2) * (∏ t ∈ G, ‖UX (x t) (y t)‖ ^ 2)
              ≤ 1 * (∏ t ∈ G, ‖UX (x t) (y t)‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hrest (Finset.prod_nonneg fun t _ => sq_nonneg _)
            _ = ∏ t ∈ G, ‖UX (x t) (y t)‖ ^ 2 := one_mul _
      _ ≤ ∏ _t ∈ G, sepBaseR ^ (-α) :=
          hfin_prod_le G _ _ (fun t _ => sq_nonneg _) hG
      _ = (sepBaseR ^ (-α)) ^ G.card := Finset.prod_const _
      _ = sepBaseR ^ (-α * (G.card : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
  constructor
  · intro x hx y hy
    have hx2 : (countSym 2 x : ℝ) ≤ 0.01 * (n : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hx1 : (countSym 1 x : ℝ) ≤ 0.11 * (n : ℝ) := (Finset.mem_filter.mp hx).2
    have hy0 : (countNonzero y : ℝ) ≤ 0.01 * (n : ℝ) := (Finset.mem_filter.mp hy).2
    let S₂ := Finset.univ.filter (fun t : Fin n => x t = 2)
    let S₁ := Finset.univ.filter (fun t : Fin n => x t = 1)
    let S_y := Finset.univ.filter (fun t : Fin n => y t ≠ 0)
    let B := S₂ ∪ S₁ ∪ S_y
    let G := Bᶜ
    have hB_card : (B.card : ℝ) ≤ 0.13 * (n : ℝ) := by
      have hc1 : B.card ≤ S₂.card + S₁.card + S_y.card :=
        le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hc1_r : (B.card : ℝ) ≤ (countSym 2 x : ℝ) + (countSym 1 x : ℝ) + (countNonzero y : ℝ) := by
        exact_mod_cast hc1
      linarith
    have hG_card : 0.87 * (n : ℝ) ≤ (G.card : ℝ) := by
      have hsum : G.card + B.card = n := by
        simp [G, Fintype.card_fin]
      have hsum_r : (G.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum
      linarith
    have hG_good : ∀ t ∈ G, ‖UX (x t) (y t)‖ ^ 2 ≤ sepBaseR ^ (-3 : ℝ) := by
      intro t ht
      simp only [G, B, S₂, S₁, S_y, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_ne_iff] at ht
      rcases ht with ⟨⟨hnot2, hnot1⟩, hy_zero⟩
      have hx_zero : x t = 0 := by
        generalize x t = c at hnot2 hnot1
        fin_cases c
        · rfl
        · exact False.elim (hnot1 rfl)
        · exact False.elim (hnot2 rfl)
      rw [hx_zero, hy_zero, h00_sq]
    calc ‖tensorPowerMat UX n x y‖ ^ 2
        ≤ sepBaseR ^ (-(3 : ℝ) * (G.card : ℝ)) := hprod_bound x y G 3 (by norm_num) hG_good
      _ ≤ sepBaseR ^ (-2.61 * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith)
  · intro x hx y hy
    have hx2 : (countSym 2 x : ℝ) ≤ 0.01 * (n : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hy0 : (countNonzero y : ℝ) ≤ 0.01 * (n : ℝ) := (Finset.mem_filter.mp hy).2
    let S₂ := Finset.univ.filter (fun t : Fin n => x t = 2)
    let S_y := Finset.univ.filter (fun t : Fin n => y t ≠ 0)
    let B := S₂ ∪ S_y
    let G := Bᶜ
    have hB_card : (B.card : ℝ) ≤ 0.02 * (n : ℝ) := by
      have hc1 : B.card ≤ S₂.card + S_y.card := Finset.card_union_le _ _
      have hc1_r : (B.card : ℝ) ≤ (countSym 2 x : ℝ) + (countNonzero y : ℝ) := by exact_mod_cast hc1
      linarith
    have hG_card : 0.98 * (n : ℝ) ≤ (G.card : ℝ) := by
      have hsum : G.card + B.card = n := by
        simp [G, Fintype.card_fin]
      have hsum_r : (G.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum
      linarith
    have hG_good : ∀ t ∈ G, ‖UX (x t) (y t)‖ ^ 2 ≤ sepBaseR ^ (-1 : ℝ) := by
      intro t ht
      simp only [G, B, S₂, S_y, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_ne_iff] at ht
      rw [ht.2]
      exact h_not2_0 (x t) ht.1
    calc ‖tensorPowerMat UX n x y‖ ^ 2
        ≤ sepBaseR ^ (-(1 : ℝ) * (G.card : ℝ)) := hprod_bound x y G 1 (by norm_num) hG_good
      _ ≤ sepBaseR ^ (-0.98 * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith)

/-! ## 2. Coherent Three-Dimensional Signal States and Gram-Perturbation Isometric Encoder -/

/-- Coherent basis signal vectors `e₀ = ![1, 0, 0]`, `e₁ = ![0, 1, 0]` and tilted signal vector
`cohSignalF n = sepUnitVec (2.54 n) (0.92 n) ∈ ℂ^3`. -/
def cohE0 : Fin 3 → ℂ := ![1, 0, 0]

def cohE1 : Fin 3 → ℂ := ![0, 1, 0]

def cohSignalF (n : ℕ) : Fin 3 → ℂ :=
  sepUnitVec (2.54 * (n : ℝ)) (0.92 * (n : ℝ))

def cohSignalA (n : ℕ) (x : Fin n → Fin 3) : Fin 3 → ℂ :=
  if (countSym 1 x : ℝ) ≤ 0.11 * (n : ℝ) then cohE0 else cohE1

lemma cohSignal_props {n : ℕ} (hn : 1 ≤ n) :
    star cohE0 ⬝ᵥ cohE0 = 1 ∧
    star cohE1 ⬝ᵥ cohE1 = 1 ∧
    star cohE0 ⬝ᵥ cohE1 = 0 ∧
    (∀ x : Fin n → Fin 3, star (cohSignalA n x) ⬝ᵥ cohSignalA n x = 1) ∧
    star (cohSignalF n) ⬝ᵥ cohSignalF n = 1 ∧
    star cohE0 ⬝ᵥ cohSignalF n = ((sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) : ℝ) : ℂ) ∧
    star cohE1 ⬝ᵥ cohSignalF n = ((sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) : ℝ) : ℂ) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hquarter : ∀ {α : ℝ}, 1 / 2 ≤ α → sepBaseR ^ (-α) ≤ 1 / 4 := by
    intro α hα
    calc sepBaseR ^ (-α) ≤ sepBaseR ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith)
      _ = (2 : ℝ) ^ (-50 : ℝ) := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
      _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hsum_F : sepBaseR ^ (-(2.54 * (n : ℝ))) + sepBaseR ^ (-(0.92 * (n : ℝ))) < 1 := by
    have h1 := hquarter (by linarith : (1 / 2 : ℝ) ≤ 2.54 * (n : ℝ))
    have h2 := hquarter (by linarith : (1 / 2 : ℝ) ≤ 0.92 * (n : ℝ))
    linarith
  have he0 : star cohE0 ⬝ᵥ cohE0 = 1 := by simp [cohE0, dotProduct, Fin.sum_univ_three]
  have he1 : star cohE1 ⬝ᵥ cohE1 = 1 := by simp [cohE1, dotProduct, Fin.sum_univ_three]
  have he01 : star cohE0 ⬝ᵥ cohE1 = 0 := by simp [cohE0, cohE1, dotProduct, Fin.sum_univ_three]
  refine ⟨he0, he1, he01, ?_, (sepUnitVec_and_unitary_props hsum_F).1, ?_, ?_⟩
  · intro x; unfold cohSignalA; split_ifs <;> [exact he0; exact he1]
  · simp [cohE0, cohSignalF, sepUnitVec, dotProduct, Fin.sum_univ_three]
  · simp [cohE1, cohSignalF, sepUnitVec, dotProduct, Fin.sum_univ_three]

/-- Partial trace of `V * vecProj ψ * Vᴴ` under `CPTPMap.ofIsometry V hV` when `V *ᵥ ψ` is a
product vector `(a, e) ↦ s a * η e` with unit environment vector `star η ⬝ᵥ η = 1`. -/
lemma ofIsometry_apply_vecProj_of_mulVec_prod {idx₁ idx₂ env : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    [Fintype env] [DecidableEq env]
    (V : Matrix (idx₂ × env) idx₁ ℂ) (hV : Vᴴ * V = 1)
    (ψ : idx₁ → ℂ) (s : idx₂ → ℂ) (η : env → ℂ)
    (hprod : ∀ (a : idx₂) (e : env), (V *ᵥ ψ) (a, e) = s a * η e)
    (hη : star η ⬝ᵥ η = 1) :
    (CPTPMap.ofIsometry V hV).apply (vecProj ψ) = vecProj s := by
  ext a b
  rw [CPTPMap.ofIsometry_apply]
  have hentry : ∀ e : env, (V * vecProj ψ * Vᴴ) (a, e) (b, e) =
      (s a * star (s b)) * (star (η e) * η e) := by
    intro e
    have hVψ : V * vecProj ψ * Vᴴ = vecProj (V *ᵥ ψ) := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecProj_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hVψ, vecProj_apply, hprod a e, hprod b e, star_mul']
    ring
  simp_rw [hentry, ← Finset.mul_sum]
  have hsum : (∑ e : env, star (η e) * η e) = star η ⬝ᵥ η := rfl
  rw [hsum, hη, mul_one, vecProj_apply]

/-- Universal Gram-matching isometric dilation theorem: given an index set `κ`, source columns
`S : Matrix idx₁ κ ℂ`, and target columns `T : Matrix (idx₂ × env₀) κ ℂ` with identical strictly
positive definite Gram matrix `Sᴴ * S = Tᴴ * T` (`(Sᴴ * S).PosDef`), together with any unit
vector `s₀ : idx₂ → ℂ` (`star s₀ ⬝ᵥ s₀ = 1`), there exists an isometry
`V : Matrix (idx₂ × (env₀ ⊕ idx₁)) idx₁ ℂ` (`Vᴴ * V = 1`) sending column `k` of `S` to column `k`
of `T` embedded into `Sum.inl` of the environment. -/
lemma exists_isometry_of_gram_eq_posDef {idx₁ idx₂ env₀ κ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    [Fintype env₀] [DecidableEq env₀] [Fintype κ] [DecidableEq κ]
    (S : Matrix idx₁ κ ℂ) (T : Matrix (idx₂ × env₀) κ ℂ)
    (hG_pd : (Sᴴ * S).PosDef) (hG_eq : Tᴴ * T = Sᴴ * S)
    (s₀ : idx₂ → ℂ) (hs₀ : star s₀ ⬝ᵥ s₀ = 1) :
    ∃ V : Matrix (idx₂ × (env₀ ⊕ idx₁)) idx₁ ℂ,
      Vᴴ * V = 1 ∧
      ∀ (k : κ) (a : idx₂) (e : env₀ ⊕ idx₁),
        (V *ᵥ (fun i => S i k)) (a, e) =
          match e with
          | Sum.inl e₀ => T (a, e₀) k
          | Sum.inr _ => 0 := by
  let G := Sᴴ * S
  obtain ⟨_, hG_mul, hG_zero⟩ := posDef_psdRpow_props hG_pd
  let Gh_inv := psdRpow G hG_pd.posSemidef (-1 / 2)
  let Gh := psdRpow G hG_pd.posSemidef (1 / 2)
  have hGh_inv_herm : Gh_inv.IsHermitian :=
    (psdRpow_posSemidef G hG_pd.posSemidef (-1 / 2)).isHermitian
  have hG_half_sq : Gh * Gh = G := by
    dsimp only [Gh]; rw [psdRpow_half_eq_sqrt G hG_pd.posSemidef]
    exact CFC.sqrt_mul_sqrt_self G hG_pd.posSemidef.nonneg
  have hGh_cancel : Gh_inv * Gh = 1 := by
    dsimp only [Gh_inv, Gh]; rw [hG_mul]; norm_num [hG_zero]
  have hGh_G : Gh_inv * G * Gh_inv = 1 := by
    calc Gh_inv * G * Gh_inv = Gh_inv * (Gh * Gh) * Gh_inv := by rw [hG_half_sq]
      _ = (Gh_inv * Gh) * (Gh * Gh_inv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          have hGh_cancel' : Gh * Gh_inv = 1 := by
            dsimp only [Gh_inv, Gh]; rw [hG_mul]; norm_num [hG_zero]
          rw [hGh_cancel, hGh_cancel', Matrix.one_mul]
  let S_o : Matrix idx₁ κ ℂ := S * Gh_inv
  let T_o : Matrix (idx₂ × env₀) κ ℂ := T * Gh_inv
  have hSo_orth : S_oᴴ * S_o = 1 := by
    dsimp only [S_o]
    rw [Matrix.conjTranspose_mul, hGh_inv_herm.eq]
    calc (Gh_inv * Sᴴ) * (S * Gh_inv) = Gh_inv * G * Gh_inv := by simp only [G, Matrix.mul_assoc]
      _ = 1 := hGh_G
  have hTo_orth : T_oᴴ * T_o = 1 := by
    dsimp only [T_o]
    rw [Matrix.conjTranspose_mul, hGh_inv_herm.eq]
    calc (Gh_inv * Tᴴ) * (T * Gh_inv) = Gh_inv * (Tᴴ * T) * Gh_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hG_eq]; exact hGh_G
  let P_S : Matrix idx₁ idx₁ ℂ := S_o * S_oᴴ
  let P_perp : Matrix idx₁ idx₁ ℂ := 1 - P_S
  have hPS_herm : P_Sᴴ = P_S := by
    dsimp only [P_S]; simp [Matrix.conjTranspose_mul]
  have hPperp_herm : P_perpᴴ = P_perp := by
    dsimp only [P_perp]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPS_herm]
  have hPS_sq : P_S * P_S = P_S := by
    dsimp only [P_S]
    calc (S_o * S_oᴴ) * (S_o * S_oᴴ) = S_o * (S_oᴴ * S_o) * S_oᴴ := by simp only [Matrix.mul_assoc]
      _ = S_o * S_oᴴ := by rw [hSo_orth, Matrix.mul_one]
  have hPperp_sq : P_perp * P_perp = P_perp := by
    dsimp only [P_perp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPS_sq]
    abel
  have hSo_S : S_oᴴ * S = Gh := by
    dsimp only [S_o]
    rw [Matrix.conjTranspose_mul, hGh_inv_herm.eq, Matrix.mul_assoc]
    change Gh_inv * G = Gh
    rw [← hG_half_sq, ← Matrix.mul_assoc, hGh_cancel, Matrix.one_mul]
  have hTo_S : (T_o * S_oᴴ) * S = T := by
    rw [Matrix.mul_assoc, hSo_S]
    dsimp only [T_o]
    rw [Matrix.mul_assoc, hGh_cancel, Matrix.mul_one]
  have hPperp_S : P_perp * S = 0 := by
    dsimp only [P_perp, P_S]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hSo_S]
    dsimp only [S_o]
    rw [Matrix.mul_assoc, hGh_cancel, Matrix.mul_one, sub_self]
  let A_mat : Matrix (idx₂ × env₀) idx₁ ℂ := T_o * S_oᴴ
  let V : Matrix (idx₂ × (env₀ ⊕ idx₁)) idx₁ ℂ :=
    Matrix.of fun p j =>
      match p.2 with
      | Sum.inl e₀ => A_mat (p.1, e₀) j
      | Sum.inr i => s₀ p.1 * P_perp i j
  have hAA : A_matᴴ * A_mat = P_S := by
    dsimp only [A_mat, P_S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (S_o * T_oᴴ) * (T_o * S_oᴴ) = S_o * (T_oᴴ * T_o) * S_oᴴ := by simp only [Matrix.mul_assoc]
      _ = S_o * S_oᴴ := by rw [hTo_orth, Matrix.mul_one]
  have hVV : Vᴴ * V = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Matrix.conjTranspose_apply,
      V, Matrix.of_apply]
    have h1 : (∑ a : idx₂, ∑ e₀ : env₀, star (A_mat (a, e₀) j₁) * A_mat (a, e₀) j₂) =
        (A_matᴴ * A_mat) j₁ j₂ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rfl
    have h2 : (∑ a : idx₂, ∑ i : idx₁, star (s₀ a * P_perp i j₁) * (s₀ a * P_perp i j₂)) =
        (P_perpᴴ * P_perp) j₁ j₂ := by
      have hfactor : ∀ (a : idx₂) (i : idx₁),
          star (s₀ a * P_perp i j₁) * (s₀ a * P_perp i j₂) =
          (star (s₀ a) * s₀ a) * (star (P_perp i j₁) * P_perp i j₂) := by
        intro a i; rw [star_mul']; ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
      have hs0_sum : (∑ a : idx₂, star (s₀ a) * s₀ a) = star s₀ ⬝ᵥ s₀ := rfl
      rw [hs0_sum, hs₀, one_mul, Matrix.mul_apply]
      rfl
    rw [h1, h2, hAA, hPperp_herm, hPperp_sq]
    dsimp only [P_perp]
    simp [Matrix.sub_apply]
  refine ⟨V, hVV, fun k a e => ?_⟩
  cases e with
  | inl e₀ =>
    change ∑ j : idx₁, A_mat (a, e₀) j * S j k = T (a, e₀) k
    have h := congr_fun (congr_fun hTo_S (a, e₀)) k
    simpa only [A_mat, Matrix.mul_apply] using h
  | inr i =>
    change ∑ j : idx₁, (s₀ a * P_perp i j) * S j k = 0
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have h := congr_fun (congr_fun hPperp_S i) k
    have h0 : ∑ j : idx₁, P_perp i j * S j k = 0 := by
      simpa only [Matrix.mul_apply, Matrix.zero_apply] using h
    rw [h0, mul_zero]

/-- Normalized cross-ratio matrix `cohCrossMat n : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ`
supported on `keepA n × keepB n`, together with its Frobenius-norm contraction bound
`((cohCrossMat n)ᴴ * cohCrossMat n).trace.re ≤ (9 / 64)^n ≤ 9 / 64` for all `n ≥ 1`. -/
def cohCrossMat (n : ℕ) : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ :=
  Matrix.of fun x y =>
    if x ∈ keepA n ∧ y ∈ keepB n then
      tensorPowerMat (sepUnitVecUnitary 3 1) n x y /
        (star (cohSignalA n x) ⬝ᵥ cohSignalF n)
    else 0

lemma cohCrossMat_trace_le {n : ℕ} (hn : 1 ≤ n) :
    ((cohCrossMat n)ᴴ * cohCrossMat n).trace.re ≤ (9 / 64 : ℝ) ^ n ∧
    ((1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) -
      (cohCrossMat n)ᴴ * cohCrossMat n).PosSemidef := by
  obtain ⟨hcross0, hcross1⟩ := sepSource_cross_overlap_sq_le n
  obtain ⟨_, _, _, _, _, he0F, he1F⟩ := cohSignal_props hn
  have hentry_sq : ∀ x y : Fin n → Fin 3,
      ‖cohCrossMat n x y‖ ^ 2 ≤ sepBaseR ^ (-0.06 * (n : ℝ)) := by
    intro x y
    dsimp only [cohCrossMat, Matrix.of_apply]
    by_cases hxy : x ∈ keepA n ∧ y ∈ keepB n
    · rw [if_pos hxy, norm_div, div_pow]
      rcases hxy with ⟨hxA, hyB⟩
      by_cases hx1 : (countSym 1 x : ℝ) ≤ 0.11 * (n : ℝ)
      · have hx0 : x ∈ groupA0 n := Finset.mem_filter.mpr ⟨hxA, hx1⟩
        have hsig : cohSignalA n x = cohE0 := if_pos hx1
        rw [hsig, he0F, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _),
          ← Real.rpow_natCast (sepBaseR ^ _), ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
        have hexp : -(2.54 * (n : ℝ)) / 2 * ((2 : ℕ) : ℝ) = -2.54 * (n : ℝ) := by
          push_cast; ring
        rw [hexp]
        have hden_pos : 0 < sepBaseR ^ (-2.54 * (n : ℝ)) := Real.rpow_pos_of_pos sepBaseR_pos _
        rw [div_le_iff₀ hden_pos, ← Real.rpow_add sepBaseR_pos]
        exact le_trans (hcross0 x hx0 y hyB)
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith))
      · have hx1' : x ∈ groupA1 n := Finset.mem_filter.mpr ⟨hxA, lt_of_not_ge hx1⟩
        have hsig : cohSignalA n x = cohE1 := if_neg hx1
        rw [hsig, he1F, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _),
          ← Real.rpow_natCast (sepBaseR ^ _), ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
        have hexp : -(0.92 * (n : ℝ)) / 2 * ((2 : ℕ) : ℝ) = -0.92 * (n : ℝ) := by
          push_cast; ring
        rw [hexp]
        have hden_pos : 0 < sepBaseR ^ (-0.92 * (n : ℝ)) := Real.rpow_pos_of_pos sepBaseR_pos _
        rw [div_le_iff₀ hden_pos, ← Real.rpow_add sepBaseR_pos]
        exact le_trans (hcross1 x hx1' y hyB)
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith))
    · simp only [hxy, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact Real.rpow_nonneg (le_of_lt sepBaseR_pos) _
  have htr_eq : ((cohCrossMat n)ᴴ * cohCrossMat n).trace.re =
      ∑ y : Fin n → Fin 3, ∑ x : Fin n → Fin 3, ‖cohCrossMat n x y‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hmul : star (cohCrossMat n x y) * cohCrossMat n x y =
        ((‖cohCrossMat n x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re]
  have htr_le : ((cohCrossMat n)ᴴ * cohCrossMat n).trace.re ≤ (9 / 64 : ℝ) ^ n := by
    rw [htr_eq]
    have hcard : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
      simp [Fintype.card_fin]
    calc ∑ y : Fin n → Fin 3, ∑ x : Fin n → Fin 3, ‖cohCrossMat n x y‖ ^ 2
        ≤ ∑ _y : Fin n → Fin 3, ∑ _x : Fin n → Fin 3, sepBaseR ^ (-0.06 * (n : ℝ)) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hentry_sq x y
      _ = ((3 : ℝ) ^ n) * (((3 : ℝ) ^ n) * sepBaseR ^ (-0.06 * (n : ℝ))) := by
          simp [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = (9 / 64 : ℝ) ^ n := by
          rw [sepBaseR_rpow_eq_two_rpow]
          have hexp : (100 : ℝ) * (-0.06 * (n : ℝ)) = -((6 : ℕ) * (n : ℝ)) := by
            push_cast; ring
          rw [hexp, Real.rpow_neg zero_le_two,
            Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_natCast]
          have h26 : ((2 : ℝ) ^ 6) ^ n = (64 : ℝ) ^ n := by norm_num
          rw [h26, ← mul_assoc, ← mul_pow]
          have h33 : (3 : ℝ) * 3 = 9 := by norm_num
          rw [h33, div_pow, div_eq_mul_inv]
  have hpow_le1 : (9 / 64 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨htr_le, ?_⟩
  have htr_le1 : ((cohCrossMat n)ᴴ * cohCrossMat n).trace.re ≤ 1 := le_trans htr_le hpow_le1
  have hle_tr := psd_le_trace_re_smul_one
    (Matrix.posSemidef_conjTranspose_mul_self (cohCrossMat n))
  have htr_1 : LoewnerLE ((((cohCrossMat n)ᴴ * cohCrossMat n).trace.re : ℂ) •
      (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ))
      (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) := by
    rw [LoewnerLE]
    have hsub : (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) -
        ((((cohCrossMat n)ᴴ * cohCrossMat n).trace.re : ℂ) • 1) =
        (((1 - ((cohCrossMat n)ᴴ * cohCrossMat n).trace.re : ℝ) : ℂ)) • 1 := by
      ext i j; simp [sub_mul]
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr htr_le1)
  show LoewnerLE ((cohCrossMat n)ᴴ * cohCrossMat n) 1
  exact loewnerLE_trans hle_tr htr_1

set_option maxHeartbeats 600000 in
/-- **Coherent Three-Dimensional Isometric Encoder Theorem**:
For every blocklength `n ≥ 1`, there exist a coherent three-dimensional encoder
`ℰ_n : CPTPMap (Fin n → Fin 3) (Fin 3)`, a group-1 relative weight `w_n ∈ [0, 1]`, tail weights
`τA, τB ∈ [0, cohTailBound n]`, and positive semidefinite tail-image residuals `R_A, R_B` on
`Fin 3` such that with `ρ₀ = (1 - w_n) • vecProj cohE0 + w_n • vecProj cohE1` and
`F_sig = vecProj (cohSignalF n)`:
1. `w_n ≤ (2 : ℝ)^n * sepBaseR ^ (-5.5 * (n : ℝ)) / (1 - cohTailBound n)`;
2. `ρ₀ - ℰ_n(A^{\otimes n}) = (τA : ℂ) • ρ₀ - R_A`, with `R_A.PosSemidef` and
   `R_A.trace = (τA : ℂ)` (`0 ≤ τA ≤ cohTailBound n`);
3. `F_sig - ℰ_n(B^{\otimes n}) = (τB : ℂ) • F_sig - R_B`, with `R_B.PosSemidef` and
   `R_B.trace = (τB : ℂ)` (`0 ≤ τB ≤ cohTailBound n`). -/
theorem exists_coherent_three_dim_encoder {n : ℕ} (hn : 1 ≤ n) :
    ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3)) (w τA τB : ℝ)
      (R_A R_B : Matrix (Fin 3) (Fin 3) ℂ),
      0 ≤ w ∧ w ≤ 1 ∧
      w ≤ (2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ)) / (1 - cohTailBound n) ∧
      0 ≤ τA ∧ τA ≤ cohTailBound n ∧
      0 ≤ τB ∧ τB ≤ cohTailBound n ∧
      R_A.PosSemidef ∧ R_B.PosSemidef ∧
      R_A.trace = (τA : ℂ) ∧ R_B.trace = (τB : ℂ) ∧
      let ρ₀ := ((1 - w : ℝ) : ℂ) • vecProj cohE0 + (w : ℂ) • vecProj cohE1
      let F_sig := vecProj (cohSignalF n)
      ρ₀ - ℰ.apply (tensorPowerMat sepSourceX.state0 n) = (τA : ℂ) • ρ₀ - R_A ∧
      F_sig - ℰ.apply (tensorPowerMat sepSourceX.state1 n) = (τB : ℂ) • F_sig - R_B := by
  obtain ⟨hA_nn, hA_sum, hAn_eq, hB_nn, hB_sum, hBn_eq⟩ := sepSourceProb_props
  obtain ⟨htailA, htailB, hgrp1⟩ := sepSource_tail_and_group1_bounds n
  obtain ⟨he0, he1, _, hsigA_unit, hF_unit, he0F, he1F⟩ := cohSignal_props hn
  obtain ⟨hM_tr, h1mM_psd⟩ := cohCrossMat_trace_le hn
  -- Tail bound `cohTailBound n ≤ 1 / 16` for all `n ≥ 1`:
  have htail_small : cohTailBound n ≤ 1 / 16 := by
    unfold cohTailBound
    rw [sepBaseR_rpow_eq_two_rpow]
    have h1 : (2 : ℝ) ^ (100 * (-10000 * (n : ℝ))) ≤ (2 : ℝ) ^ (-(4 : ℝ) - (n : ℝ)) := by
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) ^ n * (2 : ℝ) ^ (100 * (-10000 * (n : ℝ)))
        ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(4 : ℝ) - (n : ℝ)) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (-(4 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
      _ = 1 / 16 := by norm_num
  -- Environment construction on `env₀ = (Fin n → Fin 3) ⊕ (Fin n → Fin 3)`:
  let Word := Fin n → Fin 3
  let env₀ := Word ⊕ Word
  let M := cohCrossMat n
  let Q_rem := CFC.sqrt (1 - Mᴴ * M)
  have hQ_herm : Q_rem.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Mᴴ * M))).isHermitian
  have hQ_sq : Q_remᴴ * Q_rem = 1 - Mᴴ * M := by
    rw [hQ_herm.eq]; exact CFC.sqrt_mul_sqrt_self _ h1mM_psd.nonneg
  let ηA : Word → env₀ → ℂ := fun x => Sum.elim (Pi.single x 1) 0
  let ηB : Word → env₀ → ℂ := fun y => Sum.elim (fun x => M x y) (fun z => Q_rem z y)
  have hηA_orth : ∀ x x' : Word, star (ηA x) ⬝ᵥ ηA x' = if x = x' then 1 else 0 := by
    intro x x'
    simp only [ηA, env₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h : x = x'
    · subst h; rw [Finset.sum_eq_single x] <;> simp [Pi.single_apply]
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : z = x
      · subst hzx; simp [Pi.single_apply, Ne.symm h]
      · simp [Pi.single_apply, hzx]
  have hηB_orth : ∀ y y' : Word, star (ηB y) ⬝ᵥ ηB y' = if y = y' then 1 else 0 := by
    intro y y'
    simp only [ηB, env₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.star_apply]
    have hsum : (∑ x : Word, star (M x y) * M x y') + (∑ z : Word, star (Q_rem z y) * Q_rem z y') =
        (Mᴴ * M + Q_remᴴ * Q_rem) y y' := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Word]
    rw [hsum, hQ_sq, add_sub_cancel, Matrix.one_apply]
  have hηAB : ∀ x y : Word, star (ηA x) ⬝ᵥ ηB y = M x y := by
    intro x y
    simp only [ηA, ηB, env₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx; simp [Pi.single_apply, hzx]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  -- Retained index type `κ = keepA n ⊕ keepB n`:
  let κ := { x : Word // x ∈ keepA n } ⊕ { y : Word // y ∈ keepB n }
  let UBn := tensorPowerMat (sepUnitVecUnitary 3 1) n
  have hsum_31 : sepBaseR ^ (-3 : ℝ) + sepBaseR ^ (-1 : ℝ) < 1 := by
    have h1 : sepBaseR ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [sepBaseR_rpow_eq_two_rpow]
      calc (2 : ℝ) ^ (100 * (-1 : ℝ)) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 4 := by norm_num
    have h3 : sepBaseR ^ (-3 : ℝ) ≤ 1 / 4 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)) h1
    linarith
  have hUBn_mem := tensorPowerMat_mem_unitaryGroup (sepUnitVec_and_unitary_props hsum_31).2.1 n
  have hUBn_orth : UBnᴴ * UBn = 1 := Unitary.star_mul_self_of_mem hUBn_mem
  let S : Matrix Word κ ℂ := Matrix.of fun z k =>
    match k with
    | Sum.inl x => (Pi.single x.1 (1 : ℂ) : Word → ℂ) z
    | Sum.inr y => UBn z y.1
  let T : Matrix (Fin 3 × env₀) κ ℂ := Matrix.of fun p k =>
    match k with
    | Sum.inl x => cohSignalA n x.1 p.1 * ηA x.1 p.2
    | Sum.inr y => cohSignalF n p.1 * ηB y.1 p.2
  -- Verify `Tᴴ * T = Sᴴ * S`:
  have hGram_eq : Tᴴ * T = Sᴴ * S := by
    ext k₁ k₂
    have hT_entry : ∀ u v : Fin 3 → ℂ, ∀ η₁ η₂ : env₀ → ℂ,
        (∑ p : Fin 3 × env₀, star (u p.1 * η₁ p.2) * (v p.1 * η₂ p.2)) =
        (star u ⬝ᵥ v) * (star η₁ ⬝ᵥ η₂) := by
      intro u v η₁ η₂
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Pi.star_apply, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    cases k₁ with
    | inl x₁ =>
      cases k₂ with
      | inl x₂ =>
        have hL : (Tᴴ * T) (Sum.inl x₁) (Sum.inl x₂) = if x₁.1 = x₂.1 then 1 else 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply]
          rw [hT_entry, hηA_orth]
          by_cases h : x₁.1 = x₂.1
          · rw [if_pos h, ← h, hsigA_unit x₁.1, mul_one]
          · simp [h]
        have hR : (Sᴴ * S) (Sum.inl x₁) (Sum.inl x₂) = if x₁.1 = x₂.1 then 1 else 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply]
          change star (Pi.single x₁.1 (1 : ℂ)) ⬝ᵥ Pi.single x₂.1 (1 : ℂ) = _
          have := hηA_orth x₁.1 x₂.1
          simp only [ηA, env₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Pi.star_apply, Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero,
            add_zero] at this ⊢
          exact this
        rw [hL, hR]
      | inr y₂ =>
        have hL : (Tᴴ * T) (Sum.inl x₁) (Sum.inr y₂) = UBn x₁.1 y₂.1 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply]
          rw [hT_entry, hηAB]
          dsimp only [M, cohCrossMat, Matrix.of_apply]
          rw [if_pos ⟨x₁.2, y₂.2⟩]
          have hden_ne : star (cohSignalA n x₁.1) ⬝ᵥ cohSignalF n ≠ 0 := by
            unfold cohSignalA
            split_ifs
            · rw [he0F]; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos sepBaseR_pos _).ne'
            · rw [he1F]; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos sepBaseR_pos _).ne'
          exact mul_div_cancel₀ _ hden_ne
        have hR : (Sᴴ * S) (Sum.inl x₁) (Sum.inr y₂) = UBn x₁.1 y₂.1 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply]
          rw [Finset.sum_eq_single x₁.1]
          · simp
          · intro z _ hzx; simp [Pi.single_apply, hzx]
          · intro hx; exact False.elim (hx (Finset.mem_univ _))
        rw [hL, hR]
    | inr y₁ =>
      cases k₂ with
      | inl x₂ =>
        have hL : (Tᴴ * T) (Sum.inr y₁) (Sum.inl x₂) = star (UBn x₂.1 y₁.1) := by
          have hsym : (Tᴴ * T) (Sum.inr y₁) (Sum.inl x₂) =
              star ((Tᴴ * T) (Sum.inl x₂) (Sum.inr y₁)) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
              star_star]
            refine Finset.sum_congr rfl fun p _ => mul_comm _ _
          rw [hsym]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply]
          rw [hT_entry, hηAB]
          dsimp only [M, cohCrossMat, Matrix.of_apply]
          rw [if_pos ⟨x₂.2, y₁.2⟩]
          have hden_ne : star (cohSignalA n x₂.1) ⬝ᵥ cohSignalF n ≠ 0 := by
            unfold cohSignalA
            split_ifs
            · rw [he0F]; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos sepBaseR_pos _).ne'
            · rw [he1F]; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos sepBaseR_pos _).ne'
          rw [mul_div_cancel₀ _ hden_ne]
        have hR : (Sᴴ * S) (Sum.inr y₁) (Sum.inl x₂) = star (UBn x₂.1 y₁.1) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply]
          rw [Finset.sum_eq_single x₂.1]
          · simp
          · intro z _ hzx; simp [Pi.single_apply, hzx]
          · intro hx; exact False.elim (hx (Finset.mem_univ _))
        rw [hL, hR]
      | inr y₂ =>
        have hL : (Tᴴ * T) (Sum.inr y₁) (Sum.inr y₂) = if y₁.1 = y₂.1 then 1 else 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply]
          rw [hT_entry, hF_unit, one_mul, hηB_orth]
        have hR : (Sᴴ * S) (Sum.inr y₁) (Sum.inr y₂) = if y₁.1 = y₂.1 then 1 else 0 := by
          have h := congr_fun (congr_fun hUBn_orth y₁.1) y₂.1
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            S, Matrix.of_apply] using h
        rw [hL, hR]
  -- Strict positive definiteness of `Sᴴ * S` via `Tᴴ * T`: for `c = (cA, cB)`, the `Sum.inr`
  -- component of `T *ᵥ c` is `Q_rem *ᵥ cB_ext` and `(1 - Mᴴ * M)` is strictly positive definite!
  have hGram_pd : (Sᴴ * S).PosDef := by
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective (Matrix.posSemidef_conjTranspose_mul_self S)]
    have hker : ∀ c : κ → ℂ, (Sᴴ * S) *ᵥ c = 0 → c = 0 := by
      intro c hc
      have hTc0 : T *ᵥ c = 0 := by
        have h0 : star (T *ᵥ c) ⬝ᵥ (T *ᵥ c) = 0 :=
          calc star (T *ᵥ c) ⬝ᵥ (T *ᵥ c)
              = (star c ᵥ* Tᴴ) ⬝ᵥ (T *ᵥ c) := by rw [Matrix.star_mulVec]
            _ = star c ⬝ᵥ (Tᴴ *ᵥ (T *ᵥ c)) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star c ⬝ᵥ ((Tᴴ * T) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hGram_eq, hc, dotProduct_zero]
        exact (star_dotProduct_self_eq_zero_iff _).mp h0
      let cB_ext : Word → ℂ := fun y =>
        if hy : y ∈ keepB n then c (Sum.inr ⟨y, hy⟩) else 0
      -- First prove `Q_rem *ᵥ cB_ext = 0`, hence `cB_ext = 0`:
      have hQcB : ∀ z : Word, (Q_rem *ᵥ cB_ext) z = 0 := by
        intro z
        -- Sum `cohSignalF n a * (T *ᵥ c) (a, inr z) = 0` over `a : Fin 3`:
        have hsum_a : ∑ a : Fin 3, star (cohSignalF n a) * (T *ᵥ c) (a, Sum.inr z) = 0 := by
          simp [hTc0]
        have hexp_a : ∀ a : Fin 3, (T *ᵥ c) (a, Sum.inr z) =
            cohSignalF n a * (Q_rem *ᵥ cB_ext) z := by
          intro a
          change (∑ k : κ, T (a, Sum.inr z) k * c k) =
            cohSignalF n a * (∑ y : Word, Q_rem z y * cB_ext y)
          rw [Fintype.sum_sum_type]
          have hinl0 : (∑ x : { x : Word // x ∈ keepA n },
              T (a, Sum.inr z) (Sum.inl x) * c (Sum.inl x)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [T, ηA]
          rw [hinl0, zero_add, Finset.mul_sum]
          have hrest : (∑ y : Word, cohSignalF n a * (Q_rem z y * cB_ext y)) =
              ∑ y ∈ keepB n, cohSignalF n a * (Q_rem z y * cB_ext y) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            simp [cB_ext, hy]
          rw [hrest, ← Finset.sum_attach (keepB n)
            (fun y => cohSignalF n a * (Q_rem z y * cB_ext y))]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [T, Matrix.of_apply, ηB, Sum.elim_inr, cB_ext, y.2, ↓reduceDIte]
          ring
        simp_rw [hexp_a, ← mul_assoc, ← Finset.sum_mul] at hsum_a
        have hF1 : (∑ a : Fin 3, star (cohSignalF n a) * cohSignalF n a) =
            star (cohSignalF n) ⬝ᵥ cohSignalF n := rfl
        rw [hF1, hF_unit, one_mul] at hsum_a
        exact hsum_a
      have hcB_zero : cB_ext = 0 := by
        have h1 : star cB_ext ⬝ᵥ ((1 - Mᴴ * M) *ᵥ cB_ext) = 0 := by
          rw [← hQ_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          have : Q_rem *ᵥ cB_ext = 0 := funext hQcB
          simp [this]
        have hle_M : LoewnerLE (Mᴴ * M) (((9 / 64 : ℝ) : ℂ) • 1) := by
          refine loewnerLE_trans
            (psd_le_trace_re_smul_one (Matrix.posSemidef_conjTranspose_mul_self M)) ?_
          rw [LoewnerLE]
          have hsub : (((9 / 64 : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) -
              (((Mᴴ * M).trace.re : ℂ) • 1) =
              (((9 / 64 - (Mᴴ * M).trace.re : ℝ) : ℂ)) • 1 := by
            ext i j; simp [sub_mul]
          rw [hsub]
          have h964 : (Mᴴ * M).trace.re ≤ 9 / 64 :=
            le_trans hM_tr (by
              calc (9 / 64 : ℝ) ^ n ≤ (9 / 64 : ℝ) ^ (1 : ℕ) :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
                _ = 9 / 64 := pow_one _)
          exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr h964)
        have hre_le : (star cB_ext ⬝ᵥ ((Mᴴ * M) *ᵥ cB_ext)).re ≤
            (9 / 64) * (star cB_ext ⬝ᵥ cB_ext).re := by
          have hpsd := hle_M.re_dotProduct_nonneg cB_ext
          rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul] at hpsd
          change 0 ≤ (((9 / 64 : ℝ) : ℂ) * (star cB_ext ⬝ᵥ cB_ext) -
            star cB_ext ⬝ᵥ ((Mᴴ * M) *ᵥ cB_ext)).re at hpsd
          rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] at hpsd
          linarith
        have hre1 : (star cB_ext ⬝ᵥ cB_ext).re - (star cB_ext ⬝ᵥ ((Mᴴ * M) *ᵥ cB_ext)).re = 0 := by
          have := congr_arg Complex.re h1
          simpa [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec] using this
        have hnorm0 : (star cB_ext ⬝ᵥ cB_ext).re = 0 := by
          have hnn : 0 ≤ (star cB_ext ⬝ᵥ cB_ext).re := by
            rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re]
            exact Finset.sum_nonneg fun i _ => sq_nonneg _
          linarith
        apply (star_dotProduct_self_eq_zero_iff cB_ext).mp
        rw [star_dotProduct_self_eq_sum_norm_sq] at hnorm0 ⊢
        rw [Complex.ofReal_re] at hnorm0
        rw [hnorm0, Complex.ofReal_zero]
      have hc_inr : ∀ y : { y : Word // y ∈ keepB n }, c (Sum.inr y) = 0 := by
        intro y
        have h := congr_fun hcB_zero y.1
        simpa only [cB_ext, y.2, ↓reduceDIte, Pi.zero_apply] using h
      -- Now `c (Sum.inr y) = 0`, so `(T *ᵥ c) (a, inl x₁) = cohSignalA n x₁ a * c (inl x₁) = 0`:
      funext k
      cases k with
      | inr y => exact hc_inr y
      | inl x =>
        have hsum_a : ∑ a : Fin 3, star (cohSignalA n x.1 a) * (T *ᵥ c) (a, Sum.inl x.1) = 0 := by
          simp [hTc0]
        have hexp_a : ∀ a : Fin 3, (T *ᵥ c) (a, Sum.inl x.1) =
            cohSignalA n x.1 a * c (Sum.inl x) := by
          intro a
          simp only [Matrix.mulVec, dotProduct, κ, Fintype.sum_sum_type, T, Matrix.of_apply,
            hc_inr, mul_zero, Finset.sum_const_zero, add_zero, ηA, Sum.elim_inl]
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hxx'
            have hval_ne : x'.1 ≠ x.1 := fun h => hxx' (Subtype.ext h)
            simp [Pi.single_apply, Ne.symm hval_ne]
          · intro hx; exact False.elim (hx (Finset.mem_univ x))
        simp_rw [hexp_a, ← mul_assoc, ← Finset.sum_mul] at hsum_a
        have hA1 : (∑ a : Fin 3, star (cohSignalA n x.1 a) * cohSignalA n x.1 a) =
            star (cohSignalA n x.1) ⬝ᵥ cohSignalA n x.1 := rfl
        rw [hA1, hsigA_unit x.1, one_mul] at hsum_a
        exact hsum_a
    intro u v huv
    have h0 : (Sᴴ * S) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    exact sub_eq_zero.mp (hker (u - v) h0)
  -- Construct isometric encoder `ℰ = CPTPMap.ofIsometry V hV`:
  obtain ⟨V, hV, hV_on⟩ :=
    exists_isometry_of_gram_eq_posDef S T hGram_pd hGram_eq cohE0 he0
  let ℰ : CPTPMap Word (Fin 3) := CPTPMap.ofIsometry V hV
  have hℰ_on_A : ∀ x : { x : Word // x ∈ keepA n },
      ℰ.apply (vecProj (Pi.single x.1 (1 : ℂ))) = vecProj (cohSignalA n x.1) := by
    intro x
    let η_full : env₀ ⊕ Word → ℂ := Sum.elim (ηA x.1) 0
    have hη_unit : star η_full ⬝ᵥ η_full = 1 := by
      simpa only [η_full, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero,
        add_zero, ↓reduceIte] using hηA_orth x.1 x.1
    refine ofIsometry_apply_vecProj_of_mulVec_prod V hV (Pi.single x.1 1)
      (cohSignalA n x.1) η_full (fun a e => ?_) hη_unit
    have hcol : (fun z => S z (Sum.inl x)) = Pi.single x.1 (1 : ℂ) := rfl
    rw [← hcol, hV_on (Sum.inl x) a e]
    cases e with
    | inl e₀ => rfl
    | inr _ => simp [η_full]
  have hℰ_on_B : ∀ y : { y : Word // y ∈ keepB n },
      ℰ.apply (vecProj (fun z => UBn z y.1)) = vecProj (cohSignalF n) := by
    intro y
    let η_full : env₀ ⊕ Word → ℂ := Sum.elim (ηB y.1) 0
    have hη_unit : star η_full ⬝ᵥ η_full = 1 := by
      simpa only [η_full, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero,
        add_zero, ↓reduceIte] using hηB_orth y.1 y.1
    refine ofIsometry_apply_vecProj_of_mulVec_prod V hV (fun z => UBn z y.1)
      (cohSignalF n) η_full (fun a e => ?_) hη_unit
    have hcol : (fun z => S z (Sum.inr y)) = (fun z => UBn z y.1) := rfl
    rw [← hcol, hV_on (Sum.inr y) a e]
    cases e with
    | inl e₀ => rfl
    | inr _ => simp [η_full]
  -- Decompose `A^{\otimes n}` and `B^{\otimes n}` into retained + tail PSD sums:
  let pA : Word → ℝ := fun x => ∏ t : Fin n, sepSourceDiagProb (x t)
  let pB : Word → ℝ := fun y => ∏ t : Fin n, sepSourceTiltedProb (y t)
  have hpA_nn : ∀ x, 0 ≤ pA x := fun x => Finset.prod_nonneg fun t _ => hA_nn (x t)
  have hpB_nn : ∀ y, 0 ≤ pB y := fun y => Finset.prod_nonneg fun t _ => hB_nn (y t)
  have hpA_sum1 : ∑ x : Word, pA x = 1 := by
    have := (Fintype.prod_sum (fun (_ : Fin n) (i : Fin 3) => sepSourceDiagProb i)).symm
    simpa only [pA, hA_sum, Finset.prod_const_one] using this
  have hpB_sum1 : ∑ y : Word, pB y = 1 := by
    have := (Fintype.prod_sum (fun (_ : Fin n) (i : Fin 3) => sepSourceTiltedProb i)).symm
    simpa only [pB, hB_sum, Finset.prod_const_one] using this
  have hAn_sum : tensorPowerMat sepSourceX.state0 n =
      ∑ x : Word, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ)) := by
    rw [congr_fun hAn_eq n]
    ext z₁ z₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecProj_apply, smul_eq_mul, pA]
    by_cases hz : z₁ = z₂
    · subst hz
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single z₁]
      · simp
      · intro x _ hxz; simp [Pi.single_apply, Ne.symm hxz]
      · intro hz; exact False.elim (hz (Finset.mem_univ _))
    · rw [Matrix.diagonal_apply_ne _ hz]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx1 : z₁ = x
      · subst hx1; simp [Pi.single_apply, Ne.symm hz]
      · simp [Pi.single_apply, hx1]
  have hBn_sum : tensorPowerMat sepSourceX.state1 n =
      ∑ y : Word, (pB y : ℂ) • vecProj (fun z => UBn z y) := by
    rw [hBn_eq n]
    ext z₁ z₂
    change ((UBn * diagonal (fun y : Word => (pB y : ℂ))) * UBnᴴ) z₁ z₂ = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecProj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y]
    · simp only [Matrix.diagonal_apply_eq]; ring
    · intro k _ hky; rw [Matrix.diagonal_apply_ne _ hky, mul_zero]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  let m0 : ℝ := ∑ x ∈ groupA0 n, pA x
  let m1 : ℝ := ∑ x ∈ groupA1 n, pA x
  let τA : ℝ := ∑ x ∈ (keepA n)ᶜ, pA x
  let τB : ℝ := ∑ y ∈ (keepB n)ᶜ, pB y
  have hm0_nn : 0 ≤ m0 := Finset.sum_nonneg fun x _ => hpA_nn x
  have hm1_nn : 0 ≤ m1 := Finset.sum_nonneg fun x _ => hpA_nn x
  have hτA_nn : 0 ≤ τA := Finset.sum_nonneg fun x _ => hpA_nn x
  have hτB_nn : 0 ≤ τB := Finset.sum_nonneg fun y _ => hpB_nn y
  have hkeepA_mass : m0 + m1 = 1 - τA := by
    have hu : ∑ x ∈ keepA n, pA x = m0 + m1 := by
      rw [← groupA0_union_groupA1 n,
        Finset.sum_union (groupA0_disjoint_groupA1 n)]
    have htot : (∑ x ∈ keepA n, pA x) + τA = 1 := by
      have h := Finset.sum_add_sum_compl (keepA n) pA
      rwa [hpA_sum1] at h
    linarith
  have hkeepB_mass : ∑ y ∈ keepB n, pB y = 1 - τB := by
    have htot : (∑ y ∈ keepB n, pB y) + τB = 1 := by
      have h := Finset.sum_add_sum_compl (keepB n) pB
      rwa [hpB_sum1] at h
    linarith
  have h1mτA_pos : 0 < 1 - τA := by linarith [htailA, htail_small]
  have h1mτ_pos : 0 < 1 - cohTailBound n := by linarith [htail_small]
  let w : ℝ := m1 / (1 - τA)
  have hw_nn : 0 ≤ w := div_nonneg hm1_nn (le_of_lt h1mτA_pos)
  have hw_le1 : w ≤ 1 := (div_le_one h1mτA_pos).mpr (by linarith)
  have hw_ub : w ≤ (2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ)) / (1 - cohTailBound n) := by
    dsimp only [w]
    calc m1 / (1 - τA)
        ≤ ((2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) / (1 - τA) :=
          div_le_div_of_nonneg_right hgrp1 (le_of_lt h1mτA_pos)
      _ ≤ ((2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) / (1 - cohTailBound n) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg zero_le_two n) (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _))
            h1mτ_pos (by linarith [htailA])
  -- Helper pushing a finite `ℂ`-linear sum through `ℰ.apply`:
  have hℰ_sum : ∀ (s : Finset Word) (f : Word → Matrix Word Word ℂ),
      ℰ.apply (∑ x ∈ s, f x) = ∑ x ∈ s, ℰ.apply (f x) :=
    fun s f => map_sum ℰ.toLinearMap f s
  let A_tail : Matrix Word Word ℂ :=
    ∑ x ∈ (keepA n)ᶜ, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))
  let B_tail : Matrix Word Word ℂ :=
    ∑ y ∈ (keepB n)ᶜ, (pB y : ℂ) • vecProj (fun z => UBn z y)
  have hAtail_psd : A_tail.PosSemidef :=
    Matrix.posSemidef_sum _ fun x _ => (vecProj_posSemidef _).smul (by exact_mod_cast hpA_nn x)
  have hBtail_psd : B_tail.PosSemidef :=
    Matrix.posSemidef_sum _ fun y _ => (vecProj_posSemidef _).smul (by exact_mod_cast hpB_nn y)
  let R_A : Matrix (Fin 3) (Fin 3) ℂ := ℰ.apply A_tail
  let R_B : Matrix (Fin 3) (Fin 3) ℂ := ℰ.apply B_tail
  have hRA_tr : R_A.trace = (τA : ℂ) := by
    dsimp only [R_A, A_tail, τA]
    rw [ℰ.apply_trace, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hunit : (∑ z : Word, ‖(Pi.single x (1 : ℂ) : Word → ℂ) z‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Pi.single_apply, hzx]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    rw [Matrix.trace_smul, vecProj_trace, ← Complex.ofReal_sum, hunit,
      Complex.ofReal_one, smul_eq_mul, mul_one]
  have hRB_tr : R_B.trace = (τB : ℂ) := by
    dsimp only [R_B, B_tail, τB]
    rw [ℰ.apply_trace, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hunit : (∑ z : Word, ‖UBn z y‖ ^ 2) = 1 := by
      have h := congr_fun (congr_fun hUBn_orth y) y
      have hdot : star (fun z => UBn z y) ⬝ᵥ (fun z => UBn z y) = 1 := by
        simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      rw [star_dotProduct_self_eq_sum_norm_sq] at hdot
      exact_mod_cast hdot
    rw [Matrix.trace_smul, vecProj_trace, ← Complex.ofReal_sum, hunit,
      Complex.ofReal_one, smul_eq_mul, mul_one]
  let ρ₀ := ((1 - w : ℝ) : ℂ) • vecProj cohE0 + (w : ℂ) • vecProj cohE1
  let F_sig := vecProj (cohSignalF n)
  have hℰ_An : ℰ.apply (tensorPowerMat sepSourceX.state0 n) =
      ((1 - τA : ℝ) : ℂ) • ρ₀ + R_A := by
    have hsplit : tensorPowerMat sepSourceX.state0 n =
        (∑ x ∈ groupA0 n, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) +
        (∑ x ∈ groupA1 n, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) + A_tail := by
      have hkeep : (∑ x ∈ keepA n, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) =
          (∑ x ∈ groupA0 n, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) +
          (∑ x ∈ groupA1 n, (pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) := by
        rw [← groupA0_union_groupA1 n, Finset.sum_union (groupA0_disjoint_groupA1 n)]
      rw [hAn_sum, ← Finset.sum_add_sum_compl (keepA n), hkeep]
    rw [hsplit, ℰ.apply_add, ℰ.apply_add, hℰ_sum, hℰ_sum]
    have h0_img : (∑ x ∈ groupA0 n, ℰ.apply ((pA x : ℂ) • vecProj (Pi.single x (1 : ℂ)))) =
        (m0 : ℂ) • vecProj cohE0 := by
      have hterm : ∀ x ∈ groupA0 n,
          ℰ.apply ((pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) = (pA x : ℂ) • vecProj cohE0 := by
        intro x hx
        have hxA : x ∈ keepA n := (Finset.mem_filter.mp hx).1
        have hx1 : (countSym 1 x : ℝ) ≤ 0.11 * (n : ℝ) := (Finset.mem_filter.mp hx).2
        rw [ℰ.apply_smul, hℰ_on_A ⟨x, hxA⟩, cohSignalA, if_pos hx1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum]
    have h1_img : (∑ x ∈ groupA1 n, ℰ.apply ((pA x : ℂ) • vecProj (Pi.single x (1 : ℂ)))) =
        (m1 : ℂ) • vecProj cohE1 := by
      have hterm : ∀ x ∈ groupA1 n,
          ℰ.apply ((pA x : ℂ) • vecProj (Pi.single x (1 : ℂ))) = (pA x : ℂ) • vecProj cohE1 := by
        intro x hx
        have hxA : x ∈ keepA n := (Finset.mem_filter.mp hx).1
        have hx1 : ¬ ((countSym 1 x : ℝ) ≤ 0.11 * (n : ℝ)) := not_le.mpr (Finset.mem_filter.mp hx).2
        rw [ℰ.apply_smul, hℰ_on_A ⟨x, hxA⟩, cohSignalA, if_neg hx1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum]
    rw [h0_img, h1_img]
    have hm1_eq : m1 = (1 - τA) * w := by
      dsimp only [w]; exact (mul_div_cancel₀ m1 h1mτA_pos.ne').symm
    have hm0_eq : m0 = (1 - τA) * (1 - w) := by linarith [hkeepA_mass, hm1_eq]
    dsimp only [ρ₀, R_A]
    rw [smul_add, smul_smul, smul_smul, hm0_eq, hm1_eq]
    push_cast; rfl
  have hℰ_Bn : ℰ.apply (tensorPowerMat sepSourceX.state1 n) =
      ((1 - τB : ℝ) : ℂ) • F_sig + R_B := by
    have hsplit : tensorPowerMat sepSourceX.state1 n =
        (∑ y ∈ keepB n, (pB y : ℂ) • vecProj (fun z => UBn z y)) + B_tail := by
      rw [hBn_sum, ← Finset.sum_add_sum_compl (keepB n)]
    rw [hsplit, ℰ.apply_add, hℰ_sum]
    have h_img : (∑ y ∈ keepB n, ℰ.apply ((pB y : ℂ) • vecProj (fun z => UBn z y))) =
        ((1 - τB : ℝ) : ℂ) • F_sig := by
      have hterm : ∀ y ∈ keepB n,
          ℰ.apply ((pB y : ℂ) • vecProj (fun z => UBn z y)) = (pB y : ℂ) • F_sig := by
        intro y hy
        rw [ℰ.apply_smul, hℰ_on_B ⟨y, hy⟩]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hkeepB_mass]
    rw [h_img]
  refine ⟨ℰ, w, τA, τB, R_A, R_B, hw_nn, hw_le1, hw_ub, hτA_nn, htailA, hτB_nn, htailB,
    ℰ.apply_posSemidef hAtail_psd, ℰ.apply_posSemidef hBtail_psd, hRA_tr, hRB_tr, ?_, ?_⟩
  · change ρ₀ - ℰ.apply (tensorPowerMat sepSourceX.state0 n) = (τA : ℂ) • ρ₀ - R_A
    rw [hℰ_An]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  · change F_sig - ℰ.apply (tensorPowerMat sepSourceX.state1 n) = (τB : ℂ) • F_sig - R_B
    rw [hℰ_Bn]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring

end ClassicalEncoding

/-! ## 3. Depolarizing-Padded Uhlmann Purification Alignment Decoder -/

/-- Depolarizing floor weight `ζ_n = R^{-1001 n}` on `n`-copy target space. -/
def cohDecodeZeta (n : ℕ) : ℝ :=
  sepBaseR ^ (-1001 * (n : ℝ))

/-- All-ones `n`-letter word `1^n : Fin n → Fin 3`. -/
def allOnesWord (n : ℕ) : Fin n → Fin 3 := fun _ => 1

private lemma ofReal_nonneg_c (r : ℝ) (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  exact_mod_cast hr

private lemma posSemidef_of_loewnerLE {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hAB : LoewnerLE A B) : B.PosSemidef := by
  have h := hA.add hAB
  rwa [add_sub_cancel] at h

private lemma star_ofReal_c (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

private lemma sepBaseR_neg_le_eighth {α : ℝ} (hα : 1 / 2 ≤ α) :
    sepBaseR ^ (-α) ≤ 1 / 8 := by
  calc sepBaseR ^ (-α) ≤ sepBaseR ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith)
    _ = (2 : ℝ) ^ (-50 : ℝ) := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
    _ ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 1 / 8 := by norm_num

private lemma trace_re_mono_left {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X₁ X₂ Y : Matrix idx idx ℂ} (hX : LoewnerLE X₁ X₂) (hY : Y.PosSemidef) :
    (X₁ * Y).trace.re ≤ (X₂ * Y).trace.re := by
  let SY := CFC.sqrt Y
  have hSY_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have hSY_sq := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hX SY)
  have hcyc : ∀ Z : Matrix idx idx ℂ, (SY * Z * SYᴴ).trace = (Z * Y).trace := by
    intro Z
    rw [hSY_herm, Matrix.trace_mul_comm (SY * Z) SY, ← Matrix.mul_assoc, hSY_sq,
      Matrix.trace_mul_comm]
  rwa [hcyc, hcyc] at hle

private lemma trace_re_mono_right {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X Y₁ Y₂ : Matrix idx idx ℂ} (hX : X.PosSemidef) (hY : LoewnerLE Y₁ Y₂) :
    (X * Y₁).trace.re ≤ (X * Y₂).trace.re := by
  let SX := CFC.sqrt X
  have hSX_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hSX_sq := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hY SX)
  have hcyc : ∀ Z : Matrix idx idx ℂ, (SX * Z * SXᴴ).trace = (X * Z).trace := by
    intro Z; rw [hSX_herm, Matrix.trace_mul_cycle SX Z SX, hSX_sq]
  rwa [hcyc, hcyc] at hle

/-- Eigenvalue floors and single-copy overlap lower bounds for `sepTargetY^{\otimes n}`:
1. `R^{-1000 n} • 1 ≤ C^{\otimes n}`;
2. `(R^{-1000} / 3)^n • 1 ≤ D^{\otimes n}`;
3. `(R^{-4 n}) • vecProj (Pi.single 1^n 1) ≤ C^{\otimes n}`;
4. `(1 / 2 * R^{-2.5})^n ≤ Re Tr(C^{\otimes n} D^{\otimes n})`;
5. `(1 / 2 * R^{-0.8})^n ≤ Re Tr(vecProj (Pi.single 1^n 1) * D^{\otimes n})`. -/
lemma sepTarget_floors_and_overlaps {n : ℕ} (_hn : 1 ≤ n) :
    let Word := Fin n → Fin 3
    let Cn := tensorPowerMat sepTargetY.state0 n
    let Dn := tensorPowerMat sepTargetY.state1 n
    let S1 := vecProj (Pi.single (allOnesWord n) (1 : ℂ) : Word → ℂ)
    LoewnerLE (((sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) Cn ∧
    LoewnerLE ((((sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) Dn ∧
    LoewnerLE (((sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1) Cn ∧
    ((1 / 2) * sepBaseR ^ (-2.5 : ℝ)) ^ n ≤ (Cn * Dn).trace.re ∧
    ((1 / 2) * sepBaseR ^ (-0.8 : ℝ)) ^ n ≤ (S1 * Dn).trace.re := by
  intro Word Cn Dn S1
  have h4_le : sepBaseR ^ (-4 : ℝ) ≤ 1 / 8 := sepBaseR_neg_le_eighth (by norm_num)
  have h1000_le : sepBaseR ^ (-1000 : ℝ) ≤ 1 / 8 := sepBaseR_neg_le_eighth (by norm_num)
  have h1000_pos : 0 < sepBaseR ^ (-1000 : ℝ) := Real.rpow_pos_of_pos sepBaseR_pos _
  let dC : Fin 3 → ℝ :=
    ![1 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ),
      sepBaseR ^ (-4 : ℝ), sepBaseR ^ (-1000 : ℝ)]
  have hdC_ge : ∀ i : Fin 3, sepBaseR ^ (-1000 : ℝ) ≤ dC i := by
    intro i; fin_cases i <;>
      simp only [dC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · linarith [h4_le, h1000_le]
    · exact Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
    · exact le_rfl
  have hC_eq : sepTargetY.state0 = diagonal (fun i => (dC i : ℂ)) := by
    change sepDiagState 4 1000 = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [sepDiagState, dC]
  have hCn_diag : Cn = diagonal (fun x : Word => ((∏ t : Fin n, dC (x t) : ℝ) : ℂ)) := by
    dsimp only [Cn]; rw [hC_eq, tensorPowerMat_diagonal_real]
  have hfin_prod_le : ∀ (f g : Fin n → ℝ),
      (∀ t, 0 ≤ f t) → (∀ t, f t ≤ g t) → ∏ t : Fin n, f t ≤ ∏ t : Fin n, g t := by
    intro f g hf hfg
    have haux : ∀ (s : Finset (Fin n)), ∏ t ∈ s, f t ≤ ∏ t ∈ s, g t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun t _ => hf t)
          (le_trans (hf a) (hfg a))
    exact haux Finset.univ
  -- 1. `R^{-1000 n} • 1 ≤ Cn`:
  have h1_Cn : LoewnerLE (((sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) Cn := by
    have hsub : Cn - ((sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • (1 : Matrix Word Word ℂ) =
        diagonal (fun x : Word =>
          ((((∏ t : Fin n, dC (x t)) - sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ))) := by
      rw [hCn_diag]
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [Complex.ofReal_sub]
      · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    rw [LoewnerLE, hsub, Matrix.posSemidef_diagonal_iff]
    intro x
    have hge : sepBaseR ^ (-1000 * (n : ℝ)) ≤ ∏ t : Fin n, dC (x t) := by
      have hpow : sepBaseR ^ (-1000 * (n : ℝ)) = ∏ _t : Fin n, sepBaseR ^ (-1000 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      rw [hpow]
      exact hfin_prod_le _ _ (fun _ => le_of_lt h1000_pos) (fun t => hdC_ge (x t))
    exact_mod_cast sub_nonneg.mpr hge
  -- 2. `(R^{-1000} / 3)^n • 1 ≤ Dn`:
  have hsum_Y : sepBaseR ^ (-(5 / 2 : ℝ)) + sepBaseR ^ (-(4 / 5 : ℝ)) < 1 := by
    have ha := sepBaseR_neg_le_eighth (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)
    have hb := sepBaseR_neg_le_eighth (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5)
    linarith
  obtain ⟨hD_spec, _⟩ := sepTiltedState_spectral_and_faithful hsum_Y (by norm_num : (0 : ℝ) < 1000)
  let dD : Fin 3 → ℝ :=
    ![1 - (2 / 3) * sepBaseR ^ (-1000 : ℝ),
      sepBaseR ^ (-1000 : ℝ) / 3, sepBaseR ^ (-1000 : ℝ) / 3]
  have hdD_ge : ∀ i : Fin 3, sepBaseR ^ (-1000 : ℝ) / 3 ≤ dD i := by
    intro i; fin_cases i <;>
      simp only [dD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] <;> linarith [h1000_le]
  let UY := sepUnitVecUnitary (5 / 2) (4 / 5)
  have hUY_mem := (sepUnitVec_and_unitary_props hsum_Y).2.1
  have hUYn_mem := tensorPowerMat_mem_unitaryGroup hUY_mem n
  have hUYn_mul' : tensorPowerMat UY n * (tensorPowerMat UY n)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hUYn_mem
  have hD_sp' : sepTargetY.state1 = UY * diagonal (fun i => (dD i : ℂ)) * UYᴴ := by
    change sepTiltedState (5 / 2) (4 / 5) 1000 = _
    rw [hD_spec]; congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [dD, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h2_Dn : LoewnerLE ((((sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) Dn := by
    have hDn_sp := tensorPowerMat_unitary_diag dD hD_sp' n
    let UYn := tensorPowerMat UY n
    have hone : (1 : Matrix Word Word ℂ) = UYn * diagonal (fun _ : Word => (1 : ℂ)) * UYnᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one]; exact hUYn_mul'.symm
    have hdiff_eq : Dn - (((sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • (1 : Matrix Word Word ℂ) =
        UYn * (diagonal (fun y : Word => ((∏ t : Fin n, dD (y t) : ℝ) : ℂ)) -
          ((((sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • diagonal (fun _ : Word => (1 : ℂ)))) *
          UYnᴴ := by
      dsimp only [Dn]
      rw [hDn_sp, hone, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [LoewnerLE, hdiff_eq]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ UYn
    have hdiag_sub : diagonal (fun y : Word => ((∏ t : Fin n, dD (y t) : ℝ) : ℂ)) -
        ((((sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • diagonal (fun _ : Word => (1 : ℂ))) =
        diagonal (fun y : Word =>
          ((((∏ t : Fin n, dD (y t)) - (sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ))) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [Complex.ofReal_sub]
      · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    rw [hdiag_sub, Matrix.posSemidef_diagonal_iff]
    intro y
    have hge : (sepBaseR ^ (-1000 : ℝ) / 3) ^ n ≤ ∏ t : Fin n, dD (y t) := by
      have hpow : (sepBaseR ^ (-1000 : ℝ) / 3) ^ n =
          ∏ _t : Fin n, (sepBaseR ^ (-1000 : ℝ) / 3) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow]
      exact hfin_prod_le _ _ (fun _ => div_nonneg (le_of_lt h1000_pos) (by norm_num))
        (fun t => hdD_ge (y t))
    exact_mod_cast sub_nonneg.mpr hge
  -- 3. `R^{-4 n} • S1 ≤ Cn`:
  have h3_S1 : LoewnerLE (((sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1) Cn := by
    have hS1_diag : (((sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1) =
        diagonal (fun x : Word =>
          if x = allOnesWord n then ((sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) else 0) := by
      ext x y
      dsimp only [S1]
      simp only [Matrix.smul_apply, vecProj_apply, smul_eq_mul]
      by_cases hx : x = allOnesWord n
      · subst hx
        by_cases hy : y = allOnesWord n
        · subst hy; simp
        · simp [Matrix.diagonal_apply_ne _ (Ne.symm hy), Pi.single_apply, Ne.symm hy]
      · by_cases hxy : x = y
        · subst hxy; simp [hx, Pi.single_apply]
        · simp [Matrix.diagonal_apply_ne _ hxy, Pi.single_apply, hx]
    have hsub : Cn - (((sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1) =
        diagonal (fun x : Word =>
          ((((∏ t : Fin n, dC (x t)) -
            (if x = allOnesWord n then sepBaseR ^ (-4 * (n : ℝ)) else 0) : ℝ) : ℂ))) := by
      rw [hCn_diag, hS1_diag]
      ext x y
      by_cases hxy : x = y
      · subst hxy; by_cases hx : x = allOnesWord n <;> simp [hx, Complex.ofReal_sub]
      · simp [Matrix.diagonal_apply_ne _ hxy]
    rw [LoewnerLE, hsub, Matrix.posSemidef_diagonal_iff]
    intro x
    by_cases hx : x = allOnesWord n
    · subst hx
      simp only [↓reduceIte]
      have hval : (∏ t : Fin n, dC (allOnesWord n t)) = sepBaseR ^ (-4 * (n : ℝ)) := by
        have hdC1 : dC 1 = sepBaseR ^ (-4 : ℝ) := by
          simp [dC]
        simp only [allOnesWord, hdC1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      rw [hval, sub_self]; exact le_rfl
    · simp only [hx, ↓reduceIte, sub_zero]
      have hnn : 0 ≤ ∏ t : Fin n, dC (x t) :=
        Finset.prod_nonneg fun t _ => le_trans (le_of_lt h1000_pos) (hdC_ge (x t))
      exact_mod_cast hnn
  -- 4. `(1 / 2 * R^{-2.5})^n ≤ Re Tr(Cn * Dn)`:
  have hCD_single_im : (sepTargetY.state0 * sepTargetY.state1).trace.im = 0 := by
    let SC := CFC.sqrt sepTargetY.state0
    have hSC_herm := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg sepTargetY.state0)).isHermitian.eq
    have hSC_sq := CFC.sqrt_mul_sqrt_self _ sepTargetY.h0.1.nonneg
    have hpsd : (SC * sepTargetY.state1 * SCᴴ).PosSemidef :=
      sepTargetY.h1.1.mul_mul_conjTranspose_same SC
    have him := posSemidef_trace_im_zero hpsd
    rwa [hSC_herm, Matrix.trace_mul_cycle SC sepTargetY.state1 SC, hSC_sq] at him
  have hCD_single_lb : (1 / 2) * sepBaseR ^ (-2.5 : ℝ) ≤
      (sepTargetY.state0 * sepTargetY.state1).trace.re := by
    have hC_lb : LoewnerLE (((3 / 4 : ℝ) : ℂ) • vecProj cohE0) sepTargetY.state0 := by
      have hdiff : sepTargetY.state0 - (((3 / 4 : ℝ) : ℂ) • vecProj cohE0) =
          diagonal ![((1 / 4 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ) : ℝ) : ℂ),
            ((sepBaseR ^ (-4 : ℝ) : ℝ) : ℂ), ((sepBaseR ^ (-1000 : ℝ) : ℝ) : ℂ)] := by
        change sepDiagState 4 1000 - _ = _
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [sepDiagState, cohE0, vecProj_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_zero, star_one,
            smul_eq_mul, mul_zero, mul_one, sub_zero]
        push_cast; ring
      rw [LoewnerLE, hdiff, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      · exact_mod_cast (by linarith [h4_le, h1000_le] :
          (0 : ℝ) ≤ 1 / 4 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ))
      · exact_mod_cast (Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-4 : ℝ))
      · exact_mod_cast (le_of_lt h1000_pos)
    have hD_lb : LoewnerLE (((7 / 8 : ℝ) : ℂ) • vecProj (sepUnitVec (5 / 2) (4 / 5)))
        sepTargetY.state1 := by
      have hdiff : sepTargetY.state1 -
          (((7 / 8 : ℝ) : ℂ) • vecProj (sepUnitVec (5 / 2) (4 / 5))) =
          (((1 / 8 - sepBaseR ^ (-1000 : ℝ) : ℝ) : ℂ) • vecProj (sepUnitVec (5 / 2) (4 / 5))) +
          (((sepBaseR ^ (-1000 : ℝ) / 3 : ℝ) : ℂ) • 1) := by
        change sepTiltedState (5 / 2) (4 / 5) 1000 - _ = _
        unfold sepTiltedState
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [LoewnerLE, hdiff]
      exact ((vecProj_posSemidef _).smul (by exact_mod_cast (by linarith [h1000_le] :
        (0 : ℝ) ≤ 1 / 8 - sepBaseR ^ (-1000 : ℝ)))).add
        (Matrix.PosSemidef.one.smul
          (by exact_mod_cast div_nonneg (le_of_lt h1000_pos) (by norm_num : (0 : ℝ) ≤ 3)))
    have hs1 := trace_re_mono_left hC_lb sepTargetY.h1.1
    have hs2 := trace_re_mono_right
      ((vecProj_posSemidef cohE0).smul (ofReal_nonneg_c (3 / 4) (by norm_num))) hD_lb
    have hval : ((((3 / 4 : ℝ) : ℂ) • vecProj cohE0) *
        (((7 / 8 : ℝ) : ℂ) • vecProj (sepUnitVec (5 / 2) (4 / 5)))).trace.re =
        (21 / 32) * sepBaseR ^ (-2.5 : ℝ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        vecProj_mul_vecProj_trace, smul_eq_mul]
      have hdot : star cohE0 ⬝ᵥ sepUnitVec (5 / 2) (4 / 5) =
          ((sepBaseR ^ (-(5 / 2 : ℝ) / 2) : ℝ) : ℂ) := by
        simp [cohE0, sepUnitVec, dotProduct, Fin.sum_univ_three]
      rw [hdot, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      have hexp : -(5 / 2 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -2.5 := by push_cast; ring
      rw [hexp]
      have hmul : (((3 / 4 : ℝ) : ℂ) * ((7 / 8 : ℝ) : ℂ)) *
          ((sepBaseR ^ (-2.5 : ℝ) : ℝ) : ℂ) =
          (((21 / 32) * sepBaseR ^ (-2.5 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have h21_32 : (1 / 2) * sepBaseR ^ (-2.5 : ℝ) ≤ (21 / 32) * sepBaseR ^ (-2.5 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)
    linarith [le_trans hs2 hs1, hval, h21_32]
  have h4_CD : ((1 / 2) * sepBaseR ^ (-2.5 : ℝ)) ^ n ≤ (Cn * Dn).trace.re := by
    have htr_pow : (Cn * Dn).trace.re = ((sepTargetY.state0 * sepTargetY.state1).trace.re) ^ n := by
      dsimp only [Cn, Dn]
      rw [tensorPowerMat_mul, tensorPowerMat_trace]
      have hreal : (sepTargetY.state0 * sepTargetY.state1).trace =
          (((sepTargetY.state0 * sepTargetY.state1).trace.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hCD_single_im]
      rw [hreal]; norm_cast
    rw [htr_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)) hCD_single_lb n
  -- 5. `(1 / 2 * R^{-0.8})^n ≤ Re Tr(S1 * Dn)`:
  have h5_S1D : ((1 / 2) * sepBaseR ^ (-0.8 : ℝ)) ^ n ≤ (S1 * Dn).trace.re := by
    have htr_entry : (S1 * Dn).trace = Dn (allOnesWord n) (allOnesWord n) := by
      dsimp only [S1]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj_apply]
      rw [Finset.sum_eq_single (allOnesWord n)]
      · rw [Finset.sum_eq_single (allOnesWord n)]
        · simp
        · intro y _ hy; simp [Pi.single_apply, hy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [Pi.single_apply, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hD11_eq : sepTargetY.state1 1 1 =
        (((1 - sepBaseR ^ (-1000 : ℝ)) * (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 +
          sepBaseR ^ (-1000 : ℝ) / 3 : ℝ) : ℂ) := by
      change sepTiltedState (5 / 2) (4 / 5) 1000 1 1 = _
      simp only [sepTiltedState, sepUnitVec, vecProj_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
      push_cast; ring
    have hD11_lb : (1 / 2) * sepBaseR ^ (-0.8 : ℝ) ≤
        (1 - sepBaseR ^ (-1000 : ℝ)) * (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 +
          sepBaseR ^ (-1000 : ℝ) / 3 := by
      have hsq : (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 = sepBaseR ^ (-0.8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
        congr 1; push_cast; ring
      rw [hsq]
      have hcoef : (1 / 2) * sepBaseR ^ (-0.8 : ℝ) ≤
          (1 - sepBaseR ^ (-1000 : ℝ)) * sepBaseR ^ (-0.8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [h1000_le])
          (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)
      linarith [h1000_pos]
    rw [htr_entry]
    dsimp only [Dn]
    rw [tensorPowerMat_apply]
    have hprod_eq : (∏ _t : Fin n, sepTargetY.state1 1 1) =
        ((((1 - sepBaseR ^ (-1000 : ℝ)) * (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 +
          sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) := by
      rw [hD11_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_cast
    change (∏ t : Fin n, sepTargetY.state1 (allOnesWord n t) (allOnesWord n t)).re ≥ _
    simp only [allOnesWord]
    rw [hprod_eq, Complex.ofReal_re]
    exact pow_le_pow_left₀
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)) hD11_lb n
  exact ⟨h1_Cn, h2_Dn, h3_S1, h4_CD, h5_S1D⟩

set_option maxHeartbeats 400000 in
private lemma exists_uhlmann_alignment_channel {n : ℕ} (hn : 1 ≤ n)
    {S0 S1 T : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ}
    (hS0_psd : S0.PosSemidef) (hS1_psd : S1.PosSemidef) (hT_psd : T.PosSemidef)
    (hS0_tr : S0.trace = 1) (hS1_tr : S1.trace = 1) (hT_tr : T.trace = 1)
    (hF0_sq_gt : 2 * sepBaseR ^ (-2.54 * (n : ℝ)) < (rootFidelity S0 T) ^ 2)
    (hF1_sq_gt : 2 * sepBaseR ^ (-0.92 * (n : ℝ)) < (rootFidelity S1 T) ^ 2) :
    ∃ Φ₀ : CPTPMap (Fin 3) (Fin n → Fin 3),
      Φ₀.apply (vecProj cohE0) = S0 ∧
      Φ₀.apply (vecProj cohE1) = S1 ∧
      Φ₀.apply (vecProj (cohSignalF n)) = T := by
  let Word := Fin n → Fin 3
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨he0, he1, he01, _, hF_unit, he0F, he1F⟩ := cohSignal_props hn
  obtain ⟨Ψ_S0, Ψ_T0, hΨS0, hΨT0, htr0⟩ := uhlmann_exists_optimal_purification hS0_psd hT_psd
  obtain ⟨Ψ_S1, Ψ_T1, hΨS1, hΨT1, htr1⟩ := uhlmann_exists_optimal_purification hS1_psd hT_psd
  have hF0_pos : 0 < rootFidelity S0 T := by
    have hnn := rootFidelity_nonneg S0 T
    have hpos_L : 0 < 2 * sepBaseR ^ (-2.54 * (n : ℝ)) :=
      mul_pos two_pos (Real.rpow_pos_of_pos sepBaseR_pos _)
    by_contra hle
    have h0 : rootFidelity S0 T = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0] at hF0_sq_gt
    have hsq0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hsq0] at hF0_sq_gt
    exact lt_irrefl (0 : ℝ) (lt_trans hpos_L hF0_sq_gt)
  have hF1_pos : 0 < rootFidelity S1 T := by
    have hnn := rootFidelity_nonneg S1 T
    have hpos_L : 0 < 2 * sepBaseR ^ (-0.92 * (n : ℝ)) :=
      mul_pos two_pos (Real.rpow_pos_of_pos sepBaseR_pos _)
    by_contra hle
    have h0 : rootFidelity S1 T = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0] at hF1_sq_gt
    have hsq0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hsq0] at hF1_sq_gt
    exact lt_irrefl (0 : ℝ) (lt_trans hpos_L hF1_sq_gt)
  let α₀ : ℝ := Real.sqrt 2 * sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) / rootFidelity S0 T
  let α₁ : ℝ := Real.sqrt 2 * sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) / rootFidelity S1 T
  have hα₀_sq : α₀ ^ 2 < 1 := by
    dsimp only [α₀]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (sepBaseR ^ _),
      ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    have hexp : -(2.54 * (n : ℝ)) / 2 * ((2 : ℕ) : ℝ) = -2.54 * (n : ℝ) := by push_cast; ring
    rw [hexp, div_lt_one (sq_pos_of_pos hF0_pos)]
    exact hF0_sq_gt
  have hα₁_sq : α₁ ^ 2 < 1 := by
    dsimp only [α₁]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (sepBaseR ^ _),
      ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    have hexp : -(0.92 * (n : ℝ)) / 2 * ((2 : ℕ) : ℝ) = -0.92 * (n : ℝ) := by push_cast; ring
    rw [hexp, div_lt_one (sq_pos_of_pos hF1_pos)]
    exact hF1_sq_gt
  let β₀ : ℝ := Real.sqrt (1 - α₀ ^ 2)
  let β₁ : ℝ := Real.sqrt (1 - α₁ ^ 2)
  have hαβ₀ : α₀ ^ 2 + β₀ ^ 2 = 1 := by
    dsimp only [β₀]; rw [Real.sq_sqrt (by linarith)]; ring
  have hαβ₁ : α₁ ^ 2 + β₁ ^ 2 = 1 := by
    dsimp only [β₁]; rw [Real.sq_sqrt (by linarith)]; ring
  let s2_inv : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2_inv ^ 2 = 1 / 2 := by
    dsimp only [s2_inv]; rw [_root_.one_div_pow, Real.sq_sqrt zero_le_two]
  have hs2_cancel : Real.sqrt 2 * s2_inv = 1 :=
    mul_one_div_cancel (Real.sqrt_pos.mpr two_pos).ne'
  let S_dec : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i k =>
      match k with
      | ⟨0, _⟩ => cohE0 i
      | ⟨1, _⟩ => cohE1 i
      | ⟨2, _⟩ => cohSignalF n i
  let T_dec : Matrix (Word × (Fin 4 × Word)) (Fin 3) ℂ :=
    Matrix.of fun p k =>
      let a := p.1
      let r := p.2.1
      let e := p.2.2
      match k with
      | ⟨0, _⟩ =>
        if r = 0 then (α₀ : ℂ) * Ψ_S0 a e
        else if r = 2 then (β₀ : ℂ) * Ψ_S0 a e
        else 0
      | ⟨1, _⟩ =>
        if r = 1 then (α₁ : ℂ) * Ψ_S1 a e
        else if r = 3 then (β₁ : ℂ) * Ψ_S1 a e
        else 0
      | ⟨2, _⟩ =>
        if r = 0 then (s2_inv : ℂ) * Ψ_T0 a e
        else if r = 1 then (s2_inv : ℂ) * Ψ_T1 a e
        else 0
  have hmat_inner : ∀ (Ψ₁ Ψ₂ : Matrix Word Word ℂ),
      (∑ a : Word, ∑ e : Word, star (Ψ₁ a e) * Ψ₂ a e) = (Ψ₁ᴴ * Ψ₂).trace := by
    intro Ψ₁ Ψ₂
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hquad_trace : ∀ (c₁ c₂ : ℂ) (Ψ₁ Ψ₂ : Matrix Word Word ℂ),
      (∑ a : Word, ∑ e : Word, ((c₁ * star (Ψ₁ a e)) * (c₂ * Ψ₂ a e))) =
      (c₁ * c₂) * (Ψ₁ᴴ * Ψ₂).trace := by
    intro c₁ c₂ Ψ₁ Ψ₂
    trans (∑ a : Word, ∑ e : Word, (c₁ * c₂) * (star (Ψ₁ a e) * Ψ₂ a e))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
    · trans ((c₁ * c₂) * ∑ a : Word, ∑ e : Word, star (Ψ₁ a e) * Ψ₂ a e)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      · rw [hmat_inner]
  have hrow_mul : ∀ (c : ℂ) (Ψ : Matrix Word Word ℂ) (a b : Word),
      (∑ e : Word, (c * Ψ a e) * (c * star (Ψ b e))) =
      (c * c) * (Ψ * Ψᴴ) a b := by
    intro c Ψ a b
    trans (∑ e : Word, (c * c) * (Ψ a e * star (Ψ b e)))
    · refine Finset.sum_congr rfl fun e _ => by ring
    · rw [← Finset.mul_sum, Matrix.mul_apply]
      rfl
  have hΨS0_norm : (Ψ_S0ᴴ * Ψ_S0).trace = 1 := by
    rw [Matrix.trace_mul_comm, hΨS0, hS0_tr]
  have hΨS1_norm : (Ψ_S1ᴴ * Ψ_S1).trace = 1 := by
    rw [Matrix.trace_mul_comm, hΨS1, hS1_tr]
  have hΨT0_norm : (Ψ_T0ᴴ * Ψ_T0).trace = 1 := by
    rw [Matrix.trace_mul_comm, hΨT0, hT_tr]
  have hΨT1_norm : (Ψ_T1ᴴ * Ψ_T1).trace = 1 := by
    rw [Matrix.trace_mul_comm, hΨT1, hT_tr]
  have hGram_dec : T_decᴴ * T_dec = S_decᴴ * S_dec := by
    have hT_blk : ∀ k₁ k₂ : Fin 3,
        (T_decᴴ * T_dec) k₁ k₂ =
          ∑ r : Fin 4, ∑ a : Word, ∑ e : Word,
            star (T_dec (a, (r, e)) k₁) * T_dec (a, (r, e)) k₂ := by
      intro k₁ k₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      trans (∑ a : Word, ∑ r : Fin 4, ∑ e : Word,
          star (T_dec (a, (r, e)) k₁) * T_dec (a, (r, e)) k₂)
      · refine Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
      · exact Finset.sum_comm
    have hS_col : ∀ k₁ k₂ : Fin 3,
        (S_decᴴ * S_dec) k₁ k₂ = star (fun i => S_dec i k₁) ⬝ᵥ (fun i => S_dec i k₂) :=
      fun _ _ => rfl
    ext k₁ k₂
    rw [hT_blk k₁ k₂, hS_col k₁ k₂, Fin.sum_univ_four]
    fin_cases k₁ <;> fin_cases k₂
    · simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.reduceEq,
        ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, add_zero,
        star_mul', star_ofReal_c, he0]
      rw [hquad_trace, hquad_trace, hΨS0_norm, mul_one, mul_one]
      have hsq_eq : ((α₀ : ℂ) * (α₀ : ℂ)) + ((β₀ : ℂ) * (β₀ : ℂ)) =
          (((α₀ ^ 2 + β₀ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hsq_eq, hαβ₀, Complex.ofReal_one]
    · simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, he01]
    · simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, star_mul', star_ofReal_c, he0F]
      rw [hquad_trace, htr0]
      norm_cast
      dsimp only [α₀]
      calc (Real.sqrt 2 * sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) / rootFidelity S0 T * s2_inv) *
            rootFidelity S0 T
          = (Real.sqrt 2 * s2_inv) * sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) *
              (rootFidelity S0 T / rootFidelity S0 T) := by ring
        _ = sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) := by
            rw [hs2_cancel, div_self hF0_pos.ne', one_mul, mul_one]
    · have he10 : star cohE1 ⬝ᵥ cohE0 = 0 := by
        simp [cohE0, cohE1, dotProduct, Fin.sum_univ_three]
      simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, he10]
    · simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.mk_one, Fin.reduceEq,
        ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        star_mul', star_ofReal_c, he1]
      rw [hquad_trace, hquad_trace, hΨS1_norm, mul_one, mul_one]
      have hsq_eq : ((α₁ : ℂ) * (α₁ : ℂ)) + ((β₁ : ℂ) * (β₁ : ℂ)) =
          (((α₁ ^ 2 + β₁ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hsq_eq, hαβ₁, Complex.ofReal_one]
    · simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, star_mul', star_ofReal_c, he1F]
      rw [hquad_trace, htr1]
      norm_cast
      dsimp only [α₁]
      calc (Real.sqrt 2 * sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) / rootFidelity S1 T * s2_inv) *
            rootFidelity S1 T
          = (Real.sqrt 2 * s2_inv) * sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) *
              (rootFidelity S1 T / rootFidelity S1 T) := by ring
        _ = sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) := by
            rw [hs2_cancel, div_self hF1_pos.ne', one_mul, mul_one]
    · have hFe0 : star (cohSignalF n) ⬝ᵥ cohE0 =
          ((sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) : ℝ) : ℂ) := by
        simp [cohE0, cohSignalF, sepUnitVec, dotProduct, Fin.sum_univ_three]
      have htr0' : (Ψ_T0ᴴ * Ψ_S0).trace = (rootFidelity S0 T : ℂ) := by
        have h := congr_arg star htr0
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose] at h
        simpa [RCLike.star_def] using h
      simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, star_mul', star_ofReal_c, hFe0]
      rw [hquad_trace, htr0']
      norm_cast
      dsimp only [α₀]
      calc (s2_inv * (Real.sqrt 2 * sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) / rootFidelity S0 T)) *
            rootFidelity S0 T
          = (Real.sqrt 2 * s2_inv) * sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) *
              (rootFidelity S0 T / rootFidelity S0 T) := by ring
        _ = sepBaseR ^ (-(2.54 * (n : ℝ)) / 2) := by
            rw [hs2_cancel, div_self hF0_pos.ne', one_mul, mul_one]
    · have hFe1 : star (cohSignalF n) ⬝ᵥ cohE1 =
          ((sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) : ℝ) : ℂ) := by
        simp [cohE1, cohSignalF, sepUnitVec, dotProduct, Fin.sum_univ_three]
      have htr1' : (Ψ_T1ᴴ * Ψ_S1).trace = (rootFidelity S1 T : ℂ) := by
        have h := congr_arg star htr1
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose] at h
        simpa [RCLike.star_def] using h
      simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, star_mul', star_ofReal_c, hFe1]
      rw [hquad_trace, htr1']
      norm_cast
      dsimp only [α₁]
      calc (s2_inv * (Real.sqrt 2 * sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) / rootFidelity S1 T)) *
            rootFidelity S1 T
          = (Real.sqrt 2 * s2_inv) * sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) *
              (rootFidelity S1 T / rootFidelity S1 T) := by ring
        _ = sepBaseR ^ (-(0.92 * (n : ℝ)) / 2) := by
            rw [hs2_cancel, div_self hF1_pos.ne', one_mul, mul_one]
    · simp only [T_dec, S_dec, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero,
        add_zero, star_mul', star_ofReal_c, hF_unit]
      rw [hquad_trace, hquad_trace, hΨT0_norm, hΨT1_norm, mul_one]
      have hsq_eq : ((s2_inv : ℂ) * (s2_inv : ℂ)) + ((s2_inv : ℂ) * (s2_inv : ℂ)) =
          (((2 * s2_inv ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hsq_eq, hs2_sq]; norm_num
  have hSdec_pd : (S_decᴴ * S_dec).PosDef := by
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective
      (Matrix.posSemidef_conjTranspose_mul_self S_dec)]
    have hker : ∀ c : Fin 3 → ℂ, (S_decᴴ * S_dec) *ᵥ c = 0 → c = 0 := by
      intro c hc
      have hSc0 : S_dec *ᵥ c = 0 := by
        have h0 : star (S_dec *ᵥ c) ⬝ᵥ (S_dec *ᵥ c) = 0 :=
          calc star (S_dec *ᵥ c) ⬝ᵥ (S_dec *ᵥ c)
              = (star c ᵥ* S_decᴴ) ⬝ᵥ (S_dec *ᵥ c) := by rw [Matrix.star_mulVec]
            _ = star c ⬝ᵥ (S_decᴴ *ᵥ (S_dec *ᵥ c)) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star c ⬝ᵥ ((S_decᴴ * S_dec) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hc, dotProduct_zero]
        exact (star_dotProduct_self_eq_zero_iff _).mp h0
      have hf2_pos : 0 < Real.sqrt
          (1 - sepBaseR ^ (-(2.54 * (n : ℝ))) - sepBaseR ^ (-(0.92 * (n : ℝ)))) := by
        have h1 := sepBaseR_neg_le_eighth (by linarith : (1 / 2 : ℝ) ≤ 2.54 * (n : ℝ))
        have h2 := sepBaseR_neg_le_eighth (by linarith : (1 / 2 : ℝ) ≤ 0.92 * (n : ℝ))
        exact Real.sqrt_pos.mpr (by linarith)
      have hc2 : c 2 = 0 := by
        have h2 := congr_fun hSc0 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, S_dec, Matrix.of_apply,
          cohE0, cohE1, cohSignalF, sepUnitVec, Fin.isValue, Matrix.cons_val_two,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons,
          zero_mul, zero_add, Pi.zero_apply] at h2
        exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hf2_pos.ne')
      have hc1 : c 1 = 0 := by
        have h1 := congr_fun hSc0 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, S_dec, cohE0, cohE1, hc2] at h1
        exact h1
      have hc0 : c 0 = 0 := by
        have h0 := congr_fun hSc0 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, S_dec, cohE0, cohE1, hc2] at h0
        exact h0
      ext k; fin_cases k <;> [exact hc0; exact hc1; exact hc2]
    intro u v huv
    have h0 : (S_decᴴ * S_dec) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    exact sub_eq_zero.mp (hker (u - v) h0)
  let s_dummy : Word → ℂ := Pi.single (allOnesWord n) (1 : ℂ)
  have hs_dummy : star s_dummy ⬝ᵥ s_dummy = 1 := by
    simp only [s_dummy, dotProduct]
    rw [Finset.sum_eq_single (allOnesWord n)]
    · simp
    · intro x _ hx; simp [Pi.single_apply, hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  obtain ⟨V_dec, hV_dec, hV_dec_on⟩ :=
    exists_isometry_of_gram_eq_posDef S_dec T_dec hSdec_pd hGram_dec s_dummy hs_dummy
  let Φ₀ : CPTPMap (Fin 3) Word := CPTPMap.ofIsometry V_dec hV_dec
  have hΦ₀_col : ∀ (k : Fin 3) (a b : Word),
      Φ₀.apply (vecProj (fun i => S_dec i k)) a b =
        ∑ r : Fin 4, ∑ e : Word, T_dec (a, (r, e)) k * star (T_dec (b, (r, e)) k) := by
    intro k a b
    dsimp only [Φ₀]
    rw [CPTPMap.ofIsometry_apply]
    have hVψ : V_dec * vecProj (fun i => S_dec i k) * V_decᴴ =
        vecProj (V_dec *ᵥ (fun i => S_dec i k)) := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecProj_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hVψ, vecProj_apply]
    rw [Fintype.sum_sum_type]
    have hinr : (∑ j : Fin 3,
        (V_dec *ᵥ (fun i => S_dec i k)) (a, Sum.inr j) *
          star ((V_dec *ᵥ (fun i => S_dec i k)) (b, Sum.inr j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hV_dec_on k a (Sum.inr j), zero_mul]
    rw [hinr, add_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hV_dec_on k a (Sum.inl (r, e)), hV_dec_on k b (Sum.inl (r, e))]
  have hΦ₀_E0 : Φ₀.apply (vecProj cohE0) = S0 := by
    have hcol0 : (fun i => S_dec i 0) = cohE0 := rfl
    rw [← hcol0]; ext a b; rw [hΦ₀_col 0 a b, Fin.sum_univ_four]
    simp only [T_dec, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero,
      star_mul', star_ofReal_c]
    rw [hrow_mul, hrow_mul, hΨS0]
    have hc : ((α₀ : ℂ) * (α₀ : ℂ)) * S0 a b + ((β₀ : ℂ) * (β₀ : ℂ)) * S0 a b =
        (((α₀ ^ 2 + β₀ ^ 2 : ℝ) : ℂ)) * S0 a b := by push_cast; ring
    rw [hc, hαβ₀, Complex.ofReal_one, one_mul]
  have hΦ₀_E1 : Φ₀.apply (vecProj cohE1) = S1 := by
    have hcol1 : (fun i => S_dec i 1) = cohE1 := rfl
    rw [← hcol1]; ext a b; rw [hΦ₀_col 1 a b, Fin.sum_univ_four]
    simp only [T_dec, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      star_mul', star_ofReal_c]
    rw [hrow_mul, hrow_mul, hΨS1]
    have hc : ((α₁ : ℂ) * (α₁ : ℂ)) * S1 a b + ((β₁ : ℂ) * (β₁ : ℂ)) * S1 a b =
        (((α₁ ^ 2 + β₁ ^ 2 : ℝ) : ℂ)) * S1 a b := by push_cast; ring
    rw [hc, hαβ₁, Complex.ofReal_one, one_mul]
  have hΦ₀_F : Φ₀.apply (vecProj (cohSignalF n)) = T := by
    have hcol2 : (fun i => S_dec i 2) = cohSignalF n := rfl
    rw [← hcol2]; ext a b; rw [hΦ₀_col 2 a b, Fin.sum_univ_four]
    simp only [T_dec, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero,
      star_mul', star_ofReal_c]
    rw [hrow_mul, hrow_mul, hΨT0, hΨT1]
    have hc : ((s2_inv : ℂ) * (s2_inv : ℂ)) * T a b + ((s2_inv : ℂ) * (s2_inv : ℂ)) * T a b =
        (((2 * s2_inv ^ 2 : ℝ) : ℂ)) * T a b := by push_cast; ring
    have h2 : (((2 * (1 / 2 : ℝ) : ℝ) : ℂ)) = 1 := by norm_num
    rw [hc, hs2_sq, h2, one_mul]
  exact ⟨Φ₀, hΦ₀_E0, hΦ₀_E1, hΦ₀_F⟩

set_option maxHeartbeats 400000 in
/-- **Depolarizing-Padded Uhlmann Alignment Decoder Theorem**:
For every `n ≥ 1` and every group-1 weight `w` satisfying
`0 ≤ w ≤ (2 : ℝ)^n * sepBaseR ^ (-5.5 * (n : ℝ)) / (1 - cohTailBound n)`, there exists a
padded decoder `Λ_n : CPTPMap (Fin 3) (Fin n → Fin 3)` such that with
`ρ₀ = ((1 - w : ℝ) : ℂ) • vecProj cohE0 + (w : ℂ) • vecProj cohE1`,
`F_sig = vecProj (cohSignalF n)`, and `c₀ = cohDecodeZeta n / (3 ^ n : ℝ)`:
1. `0 < c₀` and `LoewnerLE ((c₀ : ℂ) • 1) (choiMatrix Λ_n.apply)`;
2. `Λ_n.apply ρ₀ = tensorPowerMat sepTargetY.state0 n`;
3. `Λ_n.apply F_sig = tensorPowerMat sepTargetY.state1 n`. -/
theorem exists_coherent_three_dim_padded_decoder {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ} (hw_nn : 0 ≤ w)
    (hw_ub : w ≤ (2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ)) / (1 - cohTailBound n)) :
    ∃ Λ : CPTPMap (Fin 3) (Fin n → Fin 3),
      let c₀ : ℝ := cohDecodeZeta n / ((3 : ℝ) ^ n)
      let ρ₀ := ((1 - w : ℝ) : ℂ) • vecProj cohE0 + (w : ℂ) • vecProj cohE1
      let F_sig := vecProj (cohSignalF n)
      0 < c₀ ∧
      LoewnerLE ((c₀ : ℂ) • 1) (choiMatrix Λ.apply) ∧
      Λ.apply ρ₀ = tensorPowerMat sepTargetY.state0 n ∧
      Λ.apply F_sig = tensorPowerMat sepTargetY.state1 n := by
  let Word := Fin n → Fin 3
  have hcard_Word : (Fintype.card (Fin n → Fin 3) : ℝ) = (3 : ℝ) ^ n := by
    simp [Fintype.card_fin]
  obtain ⟨hCn_fl, hDn_fl, hS1_fl, hCD_lb, hS1D_lb⟩ := sepTarget_floors_and_overlaps hn
  obtain ⟨he0, he1, he01, _, hF_unit, he0F, he1F⟩ := cohSignal_props hn
  let Cn := tensorPowerMat sepTargetY.state0 n
  let Dn := tensorPowerMat sepTargetY.state1 n
  let S1 := vecProj (Pi.single (allOnesWord n) (1 : ℂ) : Word → ℂ)
  let ζ := cohDecodeZeta n
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hζ_pos : 0 < ζ := Real.rpow_pos_of_pos sepBaseR_pos _
  have hζ_le : ζ ≤ 1 / 8 := by
    dsimp only [ζ, cohDecodeZeta]
    rw [show -1001 * (n : ℝ) = -(1001 * (n : ℝ)) by ring]
    exact sepBaseR_neg_le_eighth (by linarith : (1 / 2 : ℝ) ≤ 1001 * (n : ℝ))
  have h1mζ_pos : 0 < 1 - ζ := by linarith
  let Ω : Matrix Word Word ℂ := ((1 / ((3 : ℝ) ^ n) : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)
  have hΩ_tr : Ω.trace = 1 := by
    dsimp only [Ω]
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard_c : (Fintype.card Word : ℂ) = ((3 : ℝ) ^ n : ℝ) := by exact_mod_cast hcard_Word
    rw [hcard_c]
    norm_cast
    exact one_div_mul_cancel (by positivity)
  -- Compare `ζ • Ω` against `(1 / 8) • Cn` and `(1 / 8) • Dn`:
  have hRn_le8 : sepBaseR ^ (-(n : ℝ)) ≤ 1 / 8 :=
    sepBaseR_neg_le_eighth (by linarith : (1 / 2 : ℝ) ≤ (n : ℝ))
  have hζ_div3 : ζ * (1 / ((3 : ℝ) ^ n)) ≤ (1 / 8) * (sepBaseR ^ (-1000 : ℝ) / 3) ^ n := by
    dsimp only [ζ, cohDecodeZeta]
    have hsplit : sepBaseR ^ (-1001 * (n : ℝ)) =
        sepBaseR ^ (-(n : ℝ)) * (sepBaseR ^ (-1000 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos),
        ← Real.rpow_add sepBaseR_pos]
      congr 1; ring
    rw [hsplit, div_pow]
    calc sepBaseR ^ (-(n : ℝ)) * (sepBaseR ^ (-1000 : ℝ)) ^ n * (1 / (3 : ℝ) ^ n)
        = sepBaseR ^ (-(n : ℝ)) * ((sepBaseR ^ (-1000 : ℝ)) ^ n / (3 : ℝ) ^ n) := by ring
      _ ≤ (1 / 8) * ((sepBaseR ^ (-1000 : ℝ)) ^ n / (3 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hRn_le8
            (div_nonneg (pow_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _) n) (by positivity))
  have hζ_le_Cfl : ζ * (1 / ((3 : ℝ) ^ n)) ≤ (1 / 8) * sepBaseR ^ (-1000 * (n : ℝ)) := by
    refine le_trans hζ_div3 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [div_pow]
    have hpow : (sepBaseR ^ (-1000 : ℝ)) ^ n = sepBaseR ^ (-1000 * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    rw [hpow]
    have h3n_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact div_le_self (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _) h3n_ge1
  have hζΩ_le_Cn : LoewnerLE ((ζ : ℂ) • Ω) (((1 / 8 : ℝ) : ℂ) • Cn) := by
    have h1 : LoewnerLE ((ζ : ℂ) • Ω)
        ((((1 / 8) * sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) := by
      dsimp only [Ω]; rw [smul_smul, LoewnerLE, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (by
        have : (0 : ℝ) ≤ (1 / 8) * sepBaseR ^ (-1000 * (n : ℝ)) - ζ * (1 / (3 : ℝ) ^ n) :=
          sub_nonneg.mpr hζ_le_Cfl
        exact_mod_cast this)
    have h2 : LoewnerLE
        ((((1 / 8) * sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • (1 : Matrix Word Word ℂ))
        (((1 / 8 : ℝ) : ℂ) • Cn) := by
      rw [LoewnerLE] at hCn_fl ⊢
      have hEq : (((1 / 8 : ℝ) : ℂ) • Cn) -
          ((((1 / 8) * sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • 1) =
          (((1 / 8 : ℝ) : ℂ) • (Cn - ((sepBaseR ^ (-1000 * (n : ℝ)) : ℝ) : ℂ) • 1)) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]; exact hCn_fl.smul (ofReal_nonneg_c (1 / 8) (by norm_num))
    exact loewnerLE_trans h1 h2
  have hζΩ_le_Dn : LoewnerLE ((ζ : ℂ) • Ω) (((1 / 8 : ℝ) : ℂ) • Dn) := by
    have h1 : LoewnerLE ((ζ : ℂ) • Ω)
        ((((1 / 8) * (sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • (1 : Matrix Word Word ℂ)) := by
      dsimp only [Ω]; rw [smul_smul, LoewnerLE, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (by
        have : (0 : ℝ) ≤ (1 / 8) * (sepBaseR ^ (-1000 : ℝ) / 3) ^ n - ζ * (1 / (3 : ℝ) ^ n) :=
          sub_nonneg.mpr hζ_div3
        exact_mod_cast this)
    have h2 : LoewnerLE
        ((((1 / 8) * (sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • (1 : Matrix Word Word ℂ))
        (((1 / 8 : ℝ) : ℂ) • Dn) := by
      rw [LoewnerLE] at hDn_fl ⊢
      have hEq : (((1 / 8 : ℝ) : ℂ) • Dn) -
          ((((1 / 8) * (sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • 1) =
          (((1 / 8 : ℝ) : ℂ) • (Dn - (((sepBaseR ^ (-1000 : ℝ) / 3) ^ n : ℝ) : ℂ) • 1)) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]; exact hDn_fl.smul (ofReal_nonneg_c (1 / 8) (by norm_num))
    exact loewnerLE_trans h1 h2
  let C_p : Matrix Word Word ℂ := ((1 / (1 - ζ) : ℝ) : ℂ) • (Cn - (ζ : ℂ) • Ω)
  let T : Matrix Word Word ℂ := ((1 / (1 - ζ) : ℝ) : ℂ) • (Dn - (ζ : ℂ) • Ω)
  have hCn_psd : Cn.PosSemidef := tensorPowerMat_posSemidef sepTargetY.h0.1 n
  have hDn_psd : Dn.PosSemidef := tensorPowerMat_posSemidef sepTargetY.h1.1 n
  have h1mζ_ge1 : (1 : ℝ) ≤ 1 / (1 - ζ) := (one_le_div h1mζ_pos).mpr (by linarith)
  have hCp_lb : LoewnerLE (((7 / 8 : ℝ) : ℂ) • Cn) C_p := by
    have hsub1 : LoewnerLE (((7 / 8 : ℝ) : ℂ) • Cn) (Cn - (ζ : ℂ) • Ω) := by
      rw [LoewnerLE]
      have hEq : (Cn - (ζ : ℂ) • Ω) - (((7 / 8 : ℝ) : ℂ) • Cn) =
          (((1 / 8 : ℝ) : ℂ) • Cn - (ζ : ℂ) • Ω) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]; exact hζΩ_le_Cn
    have hscale : LoewnerLE (Cn - (ζ : ℂ) • Ω) C_p := by
      dsimp only [C_p]; rw [LoewnerLE]
      have hEq : (((1 / (1 - ζ) : ℝ) : ℂ) • (Cn - (ζ : ℂ) • Ω)) - (Cn - (ζ : ℂ) • Ω) =
          (((1 / (1 - ζ) - 1 : ℝ) : ℂ) • (Cn - (ζ : ℂ) • Ω)) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]
      have hbase_psd : (Cn - (ζ : ℂ) • Ω).PosSemidef :=
        posSemidef_of_loewnerLE (hCn_psd.smul (ofReal_nonneg_c (7 / 8) (by norm_num))) hsub1
      exact hbase_psd.smul (by exact_mod_cast sub_nonneg.mpr h1mζ_ge1)
    exact loewnerLE_trans hsub1 hscale
  have hT_lb : LoewnerLE (((7 / 8 : ℝ) : ℂ) • Dn) T := by
    have hsub1 : LoewnerLE (((7 / 8 : ℝ) : ℂ) • Dn) (Dn - (ζ : ℂ) • Ω) := by
      rw [LoewnerLE]
      have hEq : (Dn - (ζ : ℂ) • Ω) - (((7 / 8 : ℝ) : ℂ) • Dn) =
          (((1 / 8 : ℝ) : ℂ) • Dn - (ζ : ℂ) • Ω) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]; exact hζΩ_le_Dn
    have hscale : LoewnerLE (Dn - (ζ : ℂ) • Ω) T := by
      dsimp only [T]; rw [LoewnerLE]
      have hEq : (((1 / (1 - ζ) : ℝ) : ℂ) • (Dn - (ζ : ℂ) • Ω)) - (Dn - (ζ : ℂ) • Ω) =
          (((1 / (1 - ζ) - 1 : ℝ) : ℂ) • (Dn - (ζ : ℂ) • Ω)) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]
      have hbase_psd : (Dn - (ζ : ℂ) • Ω).PosSemidef :=
        posSemidef_of_loewnerLE (hDn_psd.smul (ofReal_nonneg_c (7 / 8) (by norm_num))) hsub1
      exact hbase_psd.smul (by exact_mod_cast sub_nonneg.mpr h1mζ_ge1)
    exact loewnerLE_trans hsub1 hscale
  have hT_psd : T.PosSemidef :=
    posSemidef_of_loewnerLE (hDn_psd.smul (ofReal_nonneg_c (7 / 8) (by norm_num))) hT_lb
  have hT_tr : T.trace = 1 := by
    dsimp only [T, Dn]
    rw [Matrix.trace_smul, Matrix.trace_sub, tensorPowerMat_trace, sepTargetY.h1.2, one_pow,
      Matrix.trace_smul, hΩ_tr, smul_eq_mul, smul_eq_mul, mul_one]
    have : ((1 / (1 - ζ) : ℝ) : ℂ) * (1 - (ζ : ℂ)) = 1 := by
      norm_cast; exact one_div_mul_cancel h1mζ_pos.ne'
    exact this
  have hCp_tr : C_p.trace = 1 := by
    dsimp only [C_p, Cn]
    rw [Matrix.trace_smul, Matrix.trace_sub, tensorPowerMat_trace, sepTargetY.h0.2, one_pow,
      Matrix.trace_smul, hΩ_tr, smul_eq_mul, smul_eq_mul, mul_one]
    have : ((1 / (1 - ζ) : ℝ) : ℂ) * (1 - (ζ : ℂ)) = 1 := by
      norm_cast; exact one_div_mul_cancel h1mζ_pos.ne'
    exact this
  -- Bound `w ≤ (1 / 8) * R^{-4 n}` and construct `S0 = (1 / (1 - w)) • (C_p - w • S1)`:
  have htail_small : cohTailBound n ≤ 1 / 16 := by
    unfold cohTailBound; rw [sepBaseR_rpow_eq_two_rpow]
    have h1 : (2 : ℝ) ^ (100 * (-10000 * (n : ℝ))) ≤ (2 : ℝ) ^ (-(4 : ℝ) - (n : ℝ)) := by
      have hexp_le : 100 * (-10000 * (n : ℝ)) ≤ -(4 : ℝ) - (n : ℝ) := by
        have h999 : (4 : ℝ) ≤ 999999 * (n : ℝ) :=
          le_trans (by norm_num : (4 : ℝ) ≤ 999999 * 1)
            (mul_le_mul_of_nonneg_left hn_r (by norm_num))
        calc 100 * (-10000 * (n : ℝ)) = -999999 * (n : ℝ) - (n : ℝ) := by ring
          _ ≤ -(4 : ℝ) - (n : ℝ) := by
              have : -999999 * (n : ℝ) ≤ -(4 : ℝ) := by
                have := neg_le_neg h999
                simpa [neg_mul] using this
              exact sub_le_sub_right this _
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    calc (2 : ℝ) ^ n * (2 : ℝ) ^ (100 * (-10000 * (n : ℝ)))
        ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(4 : ℝ) - (n : ℝ)) := by
          rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (-(4 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ = 1 / 16 := by norm_num
  have hw_le_R4 : w ≤ (1 / 8) * sepBaseR ^ (-4 * (n : ℝ)) := by
    have h1 : w ≤ 2 * ((2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) := by
      have hden : 1 / 2 ≤ 1 - cohTailBound n :=
        le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 16) (sub_le_sub_left htail_small 1)
      calc w ≤ ((2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) / (1 - cohTailBound n) := hw_ub
        _ ≤ ((2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) / (1 / 2) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (pow_nonneg zero_le_two n) (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _))
              (by norm_num) hden
        _ = 2 * ((2 : ℝ) ^ n * sepBaseR ^ (-5.5 * (n : ℝ))) := by ring
    have hsplit : sepBaseR ^ (-5.5 * (n : ℝ)) =
        sepBaseR ^ (-1.5 * (n : ℝ)) * sepBaseR ^ (-4 * (n : ℝ)) := by
      rw [← Real.rpow_add sepBaseR_pos]; congr 1; ring
    have hcoef : 2 * ((2 : ℝ) ^ n * sepBaseR ^ (-1.5 * (n : ℝ))) ≤ 1 / 8 := by
      rw [sepBaseR_rpow_eq_two_rpow, ← Real.rpow_natCast 2 n]
      have h2 : (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (100 * (-1.5 * (n : ℝ))) =
          (2 : ℝ) ^ (-149 * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [h2]
      have h3 : (2 : ℝ) ^ (-149 * (n : ℝ)) ≤ (2 : ℝ) ^ (-4 : ℝ) := by
        have h4 : (4 : ℝ) ≤ 149 * (n : ℝ) :=
          le_trans (by norm_num : (4 : ℝ) ≤ 149 * 1)
            (mul_le_mul_of_nonneg_left hn_r (by norm_num))
        have hneg : -149 * (n : ℝ) ≤ -(4 : ℝ) := by
          have := neg_le_neg h4; simpa [neg_mul] using this
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
      calc 2 * (2 : ℝ) ^ (-149 * (n : ℝ)) ≤ 2 * (2 : ℝ) ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_left h3 zero_le_two
        _ = 1 / 8 := by norm_num
    rw [hsplit] at h1
    calc w ≤ 2 * ((2 : ℝ) ^ n * (sepBaseR ^ (-1.5 * (n : ℝ)) * sepBaseR ^ (-4 * (n : ℝ)))) := h1
      _ = (2 * ((2 : ℝ) ^ n * sepBaseR ^ (-1.5 * (n : ℝ)))) * sepBaseR ^ (-4 * (n : ℝ)) := by
          ring
      _ ≤ (1 / 8) * sepBaseR ^ (-4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)
  have hw_le_eighth : w ≤ 1 / 8 := by
    have hR4_le1 : sepBaseR ^ (-4 * (n : ℝ)) ≤ 1 := by
      have hnonpos : -4 * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_trans zero_le_one hn_r)
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) hnonpos)
        (by rw [Real.rpow_zero])
    calc w ≤ (1 / 8) * sepBaseR ^ (-4 * (n : ℝ)) := hw_le_R4
      _ ≤ (1 / 8) * 1 := mul_le_mul_of_nonneg_left hR4_le1 (by norm_num)
      _ = 1 / 8 := mul_one _
  have h1mw_pos : 0 < 1 - w :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 8) (sub_le_sub_left hw_le_eighth 1)
  have h1mw_ge1 : (1 : ℝ) ≤ 1 / (1 - w) := (one_le_div h1mw_pos).mpr (sub_le_self 1 hw_nn)
  have hwS1_le_Cn : LoewnerLE ((w : ℂ) • S1) (((1 / 8 : ℝ) : ℂ) • Cn) := by
    have h1 : LoewnerLE ((w : ℂ) • S1)
        ((((1 / 8) * sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1) := by
      rw [LoewnerLE, ← sub_smul]
      exact (vecProj_posSemidef _).smul (by exact_mod_cast sub_nonneg.mpr hw_le_R4)
    have h2 : LoewnerLE ((((1 / 8) * sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1)
        (((1 / 8 : ℝ) : ℂ) • Cn) := by
      rw [LoewnerLE] at hS1_fl ⊢
      have hEq : (((1 / 8 : ℝ) : ℂ) • Cn) -
          ((((1 / 8) * sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1) =
          (((1 / 8 : ℝ) : ℂ) • (Cn - ((sepBaseR ^ (-4 * (n : ℝ)) : ℝ) : ℂ) • S1)) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]; exact hS1_fl.smul (ofReal_nonneg_c (1 / 8) (by norm_num))
    exact loewnerLE_trans h1 h2
  let S0 : Matrix Word Word ℂ := ((1 / (1 - w) : ℝ) : ℂ) • (C_p - (w : ℂ) • S1)
  have hS0_lb : LoewnerLE (((3 / 4 : ℝ) : ℂ) • Cn) S0 := by
    have hsub1 : LoewnerLE (((3 / 4 : ℝ) : ℂ) • Cn) (C_p - (w : ℂ) • S1) := by
      rw [LoewnerLE]
      have hEq : (C_p - (w : ℂ) • S1) - (((3 / 4 : ℝ) : ℂ) • Cn) =
          (C_p - (((7 / 8 : ℝ) : ℂ) • Cn)) + ((((1 / 8 : ℝ) : ℂ) • Cn) - (w : ℂ) • S1) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [hEq]; exact hCp_lb.add hwS1_le_Cn
    have hscale : LoewnerLE (C_p - (w : ℂ) • S1) S0 := by
      dsimp only [S0]; rw [LoewnerLE]
      have hEq : (((1 / (1 - w) : ℝ) : ℂ) • (C_p - (w : ℂ) • S1)) - (C_p - (w : ℂ) • S1) =
          (((1 / (1 - w) - 1 : ℝ) : ℂ) • (C_p - (w : ℂ) • S1)) := by
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hEq]
      have hbase_psd : (C_p - (w : ℂ) • S1).PosSemidef :=
        posSemidef_of_loewnerLE (hCn_psd.smul (ofReal_nonneg_c (3 / 4) (by norm_num))) hsub1
      exact hbase_psd.smul (by exact_mod_cast sub_nonneg.mpr h1mw_ge1)
    exact loewnerLE_trans hsub1 hscale
  have hS0_psd : S0.PosSemidef :=
    posSemidef_of_loewnerLE (hCn_psd.smul (ofReal_nonneg_c (3 / 4) (by norm_num))) hS0_lb
  have hS1_psd : S1.PosSemidef := vecProj_posSemidef _
  have hS1_tr : S1.trace = 1 := by
    dsimp only [S1]; rw [vecProj_trace]
    have h1 : (∑ x : Word, ‖(Pi.single (allOnesWord n) (1 : ℂ) : Word → ℂ) x‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single (allOnesWord n)]
      · simp
      · intro x _ hx; simp [Pi.single_apply, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  have hS0_tr : S0.trace = 1 := by
    dsimp only [S0]
    rw [Matrix.trace_smul, Matrix.trace_sub, hCp_tr, Matrix.trace_smul, hS1_tr,
      smul_eq_mul, smul_eq_mul, mul_one]
    have : ((1 / (1 - w) : ℝ) : ℂ) * (1 - (w : ℂ)) = 1 := by
      norm_cast; exact one_div_mul_cancel h1mw_pos.ne'
    exact this
  -- Squared root-fidelity lower bounds `2 * R^{-2.54 n} < F(S0, T)^2` and `2 * R^{-0.92 n} < F(S1, T)^2`:
  have hF0_sq_gt : 2 * sepBaseR ^ (-2.54 * (n : ℝ)) < (rootFidelity S0 T) ^ 2 := by
    have hfid := rootFidelity_sq_ge_trace_mul hS0_psd hT_psd
    have hm1 := trace_re_mono_left hS0_lb hT_psd
    have hm2 := trace_re_mono_right
      (hCn_psd.smul (ofReal_nonneg_c (3 / 4) (by norm_num))) hT_lb
    have hprod_tr : ((((3 / 4 : ℝ) : ℂ) • Cn) * (((7 / 8 : ℝ) : ℂ) • Dn)).trace.re =
        (21 / 32) * (Cn * Dn).trace.re := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      have h21 : ((3 / 4 : ℝ) : ℂ) * ((7 / 8 : ℝ) : ℂ) = ((21 / 32 : ℝ) : ℂ) := by norm_num
      rw [h21, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htr_ge : (21 / 32) * ((1 / 2) * sepBaseR ^ (-2.5 : ℝ)) ^ n ≤ (S0 * T).trace.re := by
      have h1 := mul_le_mul_of_nonneg_left hCD_lb (by norm_num : (0 : ℝ) ≤ 21 / 32)
      rw [← hprod_tr] at h1
      exact le_trans h1 (le_trans hm2 hm1)
    have hgap : 2 * sepBaseR ^ (-2.54 * (n : ℝ)) <
        (21 / 32) * ((1 / 2) * sepBaseR ^ (-2.5 : ℝ)) ^ n := by
      rw [mul_pow, ← Real.rpow_natCast (sepBaseR ^ (-2.5 : ℝ)),
        ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      have hsplit : sepBaseR ^ (-2.5 * (n : ℝ)) =
          sepBaseR ^ (0.04 * (n : ℝ)) * sepBaseR ^ (-2.54 * (n : ℝ)) := by
        rw [← Real.rpow_add sepBaseR_pos]; congr 1; ring
      rw [hsplit]
      have hR04 : sepBaseR ^ (0.04 * (n : ℝ)) = (16 : ℝ) ^ n := by
        rw [sepBaseR_rpow_eq_two_rpow]
        have : 100 * (0.04 * (n : ℝ)) = ((4 : ℕ) : ℝ) * (n : ℝ) := by push_cast; ring
        rw [this, Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_natCast]
        congr 1; norm_num
      rw [hR04, ← mul_assoc ((1 / 2 : ℝ) ^ n), ← mul_pow]
      have h8 : (1 / 2 : ℝ) * 16 = 8 := by norm_num
      rw [h8]
      have h8n : (8 : ℝ) ≤ (8 : ℝ) ^ n := by
        calc (8 : ℝ) = (8 : ℝ) ^ (1 : ℕ) := (pow_one 8).symm
          _ ≤ (8 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have hpos_R : 0 < sepBaseR ^ (-2.54 * (n : ℝ)) := Real.rpow_pos_of_pos sepBaseR_pos _
      calc 2 * sepBaseR ^ (-2.54 * (n : ℝ))
          < (21 / 32) * 8 * sepBaseR ^ (-2.54 * (n : ℝ)) :=
            mul_lt_mul_of_pos_right (by norm_num) hpos_R
        _ ≤ (21 / 32) * (8 : ℝ) ^ n * sepBaseR ^ (-2.54 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h8n (by norm_num)) (le_of_lt hpos_R)
        _ = (21 / 32) * ((8 : ℝ) ^ n * sepBaseR ^ (-2.54 * (n : ℝ))) := by ring
    exact lt_of_lt_of_le hgap (le_trans htr_ge hfid)
  have hF1_sq_gt : 2 * sepBaseR ^ (-0.92 * (n : ℝ)) < (rootFidelity S1 T) ^ 2 := by
    have hfid := rootFidelity_sq_ge_trace_mul hS1_psd hT_psd
    have hm1 := trace_re_mono_right hS1_psd hT_lb
    have hprod_tr : (S1 * (((7 / 8 : ℝ) : ℂ) • Dn)).trace.re =
        (7 / 8) * (S1 * Dn).trace.re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htr_ge : (7 / 8) * ((1 / 2) * sepBaseR ^ (-0.8 : ℝ)) ^ n ≤ (S1 * T).trace.re := by
      have h1 := mul_le_mul_of_nonneg_left hS1D_lb (by norm_num : (0 : ℝ) ≤ 7 / 8)
      rw [← hprod_tr] at h1
      exact le_trans h1 hm1
    have hgap : 2 * sepBaseR ^ (-0.92 * (n : ℝ)) <
        (7 / 8) * ((1 / 2) * sepBaseR ^ (-0.8 : ℝ)) ^ n := by
      rw [mul_pow, ← Real.rpow_natCast (sepBaseR ^ (-0.8 : ℝ)),
        ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      have hsplit : sepBaseR ^ (-0.8 * (n : ℝ)) =
          sepBaseR ^ (0.12 * (n : ℝ)) * sepBaseR ^ (-0.92 * (n : ℝ)) := by
        rw [← Real.rpow_add sepBaseR_pos]; congr 1; ring
      rw [hsplit]
      have hR12 : sepBaseR ^ (0.12 * (n : ℝ)) = (4096 : ℝ) ^ n := by
        rw [sepBaseR_rpow_eq_two_rpow]
        have : 100 * (0.12 * (n : ℝ)) = ((12 : ℕ) : ℝ) * (n : ℝ) := by push_cast; ring
        rw [this, Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_natCast]
        congr 1; norm_num
      rw [hR12, ← mul_assoc ((1 / 2 : ℝ) ^ n), ← mul_pow]
      have h2048 : (1 / 2 : ℝ) * 4096 = 2048 := by norm_num
      rw [h2048]
      have h2048n : (2048 : ℝ) ≤ (2048 : ℝ) ^ n := by
        calc (2048 : ℝ) = (2048 : ℝ) ^ (1 : ℕ) := (pow_one 2048).symm
          _ ≤ (2048 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have hpos_R : 0 < sepBaseR ^ (-0.92 * (n : ℝ)) := Real.rpow_pos_of_pos sepBaseR_pos _
      calc 2 * sepBaseR ^ (-0.92 * (n : ℝ))
          < (7 / 8) * 2048 * sepBaseR ^ (-0.92 * (n : ℝ)) :=
            mul_lt_mul_of_pos_right (by norm_num) hpos_R
        _ ≤ (7 / 8) * (2048 : ℝ) ^ n * sepBaseR ^ (-0.92 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2048n (by norm_num)) (le_of_lt hpos_R)
        _ = (7 / 8) * ((2048 : ℝ) ^ n * sepBaseR ^ (-0.92 * (n : ℝ))) := by ring
    exact lt_of_lt_of_le hgap (le_trans htr_ge hfid)
  obtain ⟨Φ₀, hΦ₀_E0, hΦ₀_E1, hΦ₀_F⟩ :=
    exists_uhlmann_alignment_channel hn hS0_psd hS1_psd hT_psd hS0_tr hS1_tr hT_tr
      hF0_sq_gt hF1_sq_gt
  -- Mix `Φ₀` with weight `ζ` of `CPTPMap.depolarizing`:
  let hζ_le1 : ζ ≤ 1 := le_trans hζ_le (by norm_num)
  let Λ : CPTPMap (Fin 3) (Fin n → Fin 3) :=
    CPTPMap.convexComb Φ₀ (CPTPMap.depolarizing (Fin 3) (Fin n → Fin 3)) ζ (le_of_lt hζ_pos) hζ_le1
  have hfloor : LoewnerLE (((ζ / ((3 : ℝ) ^ n) : ℝ) : ℂ) •
      (1 : Matrix (Fin 3 × (Fin n → Fin 3)) (Fin 3 × (Fin n → Fin 3)) ℂ))
      (choiMatrix Λ.apply) := by
    have hf := choiMatrix_convexComb_depolarizing_floor Φ₀ (le_of_lt hζ_pos) hζ_le1
    rwa [hcard_Word] at hf
  let ρ₀_loc := ((1 - w : ℝ) : ℂ) • vecProj cohE0 + (w : ℂ) • vecProj cohE1
  have hρ₀_tr : ρ₀_loc.trace = 1 := by
    dsimp only [ρ₀_loc]
    have htr_e0 : (vecProj cohE0).trace = 1 := by
      rw [star_dotProduct_self_eq_sum_norm_sq] at he0
      rw [vecProj_trace, ← Complex.ofReal_sum]; exact he0
    have htr_e1 : (vecProj cohE1).trace = 1 := by
      rw [star_dotProduct_self_eq_sum_norm_sq] at he1
      rw [vecProj_trace, ← Complex.ofReal_sum]; exact he1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_e0, htr_e1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    push_cast; ring
  have hF_tr : (vecProj (cohSignalF n)).trace = 1 := by
    rw [star_dotProduct_self_eq_sum_norm_sq] at hF_unit
    rw [vecProj_trace, ← Complex.ofReal_sum]; exact hF_unit
  have hΦ₀_ρ₀ : Φ₀.apply ρ₀_loc = C_p := by
    dsimp only [ρ₀_loc]
    rw [Φ₀.apply_add, Φ₀.apply_smul, Φ₀.apply_smul, hΦ₀_E0, hΦ₀_E1]
    dsimp only [S0]
    rw [smul_smul]
    have hc : ((1 - w : ℝ) : ℂ) * ((1 / (1 - w) : ℝ) : ℂ) = 1 := by
      norm_cast; exact mul_one_div_cancel h1mw_pos.ne'
    rw [hc, one_smul, sub_add_cancel]
  have hΛ_ρ₀ : Λ.apply ρ₀_loc = Cn := by
    dsimp only [Λ]
    rw [CPTPMap.convexComb_apply, hΦ₀_ρ₀, CPTPMap.depolarizing_apply, hρ₀_tr, one_mul,
      hcard_Word]
    change ((1 - ζ : ℝ) : ℂ) • (((1 / (1 - ζ) : ℝ) : ℂ) • (Cn - (ζ : ℂ) • Ω)) + (ζ : ℂ) • Ω = Cn
    rw [smul_smul]
    have hc : ((1 - ζ : ℝ) : ℂ) * ((1 / (1 - ζ) : ℝ) : ℂ) = 1 := by
      norm_cast; exact mul_one_div_cancel h1mζ_pos.ne'
    rw [hc, one_smul, sub_add_cancel]
  have hΛ_F : Λ.apply (vecProj (cohSignalF n)) = Dn := by
    dsimp only [Λ]
    rw [CPTPMap.convexComb_apply, hΦ₀_F, CPTPMap.depolarizing_apply, hF_tr, one_mul,
      hcard_Word]
    change ((1 - ζ : ℝ) : ℂ) • (((1 / (1 - ζ) : ℝ) : ℂ) • (Dn - (ζ : ℂ) • Ω)) + (ζ : ℂ) • Ω = Dn
    rw [smul_smul]
    have hc : ((1 - ζ : ℝ) : ℂ) * ((1 / (1 - ζ) : ℝ) : ℂ) = 1 := by
      norm_cast; exact mul_one_div_cancel h1mζ_pos.ne'
    rw [hc, one_smul, sub_add_cancel]
  exact ⟨Λ, div_pos hζ_pos (by positivity), hfloor, hΛ_ρ₀, hΛ_F⟩

/-! ## 4. Biorthogonal Diagonal Readout, Zero-Error Correction, and Main Separation Theorem -/

private lemma posSemidef_fin3_diag_props {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) :
    (∀ i : Fin 3, M i i = ((M i i).re : ℂ) ∧ 0 ≤ (M i i).re) ∧
    (M 0 0).re + (M 1 1).re + (M 2 2).re = M.trace.re := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · apply Complex.ext
    · simp
    · have him := congr_arg Complex.im (congr_fun (congr_fun hM.isHermitian.eq i) i)
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  · let ei : Fin 3 → ℂ := Pi.single i (1 : ℂ)
    have hnn := hM.re_dotProduct_nonneg ei
    have hval : star ei ⬝ᵥ (M *ᵥ ei) = M i i := by
      simp only [ei, dotProduct, Matrix.mulVec]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    change 0 ≤ (star ei ⬝ᵥ (M *ᵥ ei)).re at hnn
    rwa [hval] at hnn
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Complex.add_re]

private def diagReadout (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal ![(a : ℂ), (a : ℂ), (b : ℂ)]

private lemma diagReadout_props (a b : ℝ) (ha_lo : -2 ≤ a) (ha_hi : a ≤ 2)
    (hb_lo : -2 ≤ b) (hb_hi : b ≤ 2) :
    (diagReadout a b).IsHermitian ∧
    LoewnerLE (-((2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (diagReadout a b) ∧
    LoewnerLE (diagReadout a b) (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagReadout]
  · have hdiff : diagReadout a b - (-((2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        diagonal ![((a + 2 : ℝ) : ℂ), ((a + 2 : ℝ) : ℂ), ((b + 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [diagReadout, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_one,
          mul_zero, neg_zero, sub_zero] <;>
        (push_cast; ring)
    rw [LoewnerLE, hdiff, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact ofReal_nonneg_c (a + 2) (by linarith)
    · exact ofReal_nonneg_c (a + 2) (by linarith)
    · exact ofReal_nonneg_c (b + 2) (by linarith)
  · have hdiff : (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) - diagReadout a b =
        diagonal ![((2 - a : ℝ) : ℂ), ((2 - a : ℝ) : ℂ), ((2 - b : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [diagReadout, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_one,
          mul_zero, sub_zero] <;>
        (push_cast; ring)
    rw [LoewnerLE, hdiff, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact ofReal_nonneg_c (2 - a) (by linarith)
    · exact ofReal_nonneg_c (2 - a) (by linarith)
    · exact ofReal_nonneg_c (2 - b) (by linarith)

private lemma diagReadout_trace_mul (a b : ℝ) {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : ∀ i : Fin 3, X i i = ((X i i).re : ℂ)) :
    (diagReadout a b * X).trace =
      (((a * ((X 0 0).re + (X 1 1).re) + b * (X 2 2).re) : ℝ) : ℂ) := by
  simp only [diagReadout, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.diagonal_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  conv_lhs => rw [hX 0, hX 1, hX 2]
  push_cast; ring

private lemma exists_fin3_biorthogonal_readout
    {ρ_enc σ_enc : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ_psd : ρ_enc.PosSemidef) (hσ_psd : σ_enc.PosSemidef)
    (hρ_tr : ρ_enc.trace = 1) (hσ_tr : σ_enc.trace = 1)
    (hρ22 : (ρ_enc 2 2).re ≤ 1 / 16) (hσ22 : 11 / 16 ≤ (σ_enc 2 2).re) :
    ∃ L₀ L₁ : Matrix (Fin 3) (Fin 3) ℂ,
      L₀.IsHermitian ∧ L₁.IsHermitian ∧
      LoewnerLE (-((2 : ℝ) : ℂ) • 1) L₀ ∧ LoewnerLE L₀ (((2 : ℝ) : ℂ) • 1) ∧
      LoewnerLE (-((2 : ℝ) : ℂ) • 1) L₁ ∧ LoewnerLE L₁ (((2 : ℝ) : ℂ) • 1) ∧
      (L₀ * ρ_enc).trace = 1 ∧ (L₀ * σ_enc).trace = 0 ∧
      (L₁ * ρ_enc).trace = 0 ∧ (L₁ * σ_enc).trace = 1 := by
  obtain ⟨hρ_d, hρ_sum⟩ := posSemidef_fin3_diag_props hρ_psd
  obtain ⟨hσ_d, hσ_sum⟩ := posSemidef_fin3_diag_props hσ_psd
  rw [hρ_tr, Complex.one_re] at hρ_sum
  rw [hσ_tr, Complex.one_re] at hσ_sum
  let p₀ : ℝ := (ρ_enc 0 0).re + (ρ_enc 1 1).re
  let p₁ : ℝ := (σ_enc 0 0).re + (σ_enc 1 1).re
  have hρ2_nn : 0 ≤ (ρ_enc 2 2).re := (hρ_d 2).2
  have hσ0_nn : 0 ≤ (σ_enc 0 0).re := (hσ_d 0).2
  have hσ1_nn : 0 ≤ (σ_enc 1 1).re := (hσ_d 1).2
  have hp₀_ge : 15 / 16 ≤ p₀ := by dsimp only [p₀]; linarith
  have hp₀_le : p₀ ≤ 1 := by dsimp only [p₀]; linarith
  have hp₁_ge : 0 ≤ p₁ := by dsimp only [p₁]; linarith
  have hp₁_le : p₁ ≤ 5 / 16 := by dsimp only [p₁]; linarith
  have hρ2_eq : (ρ_enc 2 2).re = 1 - p₀ := by dsimp only [p₀]; linarith
  have hσ2_eq : (σ_enc 2 2).re = 1 - p₁ := by dsimp only [p₁]; linarith
  have hΔ_ge : 1 / 2 ≤ p₀ - p₁ := by linarith
  have hΔ_pos : 0 < p₀ - p₁ := by linarith
  let a₀ : ℝ := (1 - p₁) / (p₀ - p₁)
  let b₀ : ℝ := -p₁ / (p₀ - p₁)
  let a₁ : ℝ := -(1 - p₀) / (p₀ - p₁)
  let b₁ : ℝ := p₀ / (p₀ - p₁)
  obtain ⟨hL₀_h, hL₀_lo, hL₀_hi⟩ := diagReadout_props a₀ b₀
    ((le_div_iff₀ hΔ_pos).mpr (by linarith))
    ((div_le_iff₀ hΔ_pos).mpr (by linarith))
    ((le_div_iff₀ hΔ_pos).mpr (by linarith))
    ((div_le_iff₀ hΔ_pos).mpr (by linarith))
  obtain ⟨hL₁_h, hL₁_lo, hL₁_hi⟩ := diagReadout_props a₁ b₁
    ((le_div_iff₀ hΔ_pos).mpr (by linarith))
    ((div_le_iff₀ hΔ_pos).mpr (by linarith))
    ((le_div_iff₀ hΔ_pos).mpr (by linarith))
    ((div_le_iff₀ hΔ_pos).mpr (by linarith))
  refine ⟨diagReadout a₀ b₀, diagReadout a₁ b₁,
    hL₀_h, hL₁_h, hL₀_lo, hL₀_hi, hL₁_lo, hL₁_hi, ?_, ?_, ?_, ?_⟩
  · rw [diagReadout_trace_mul a₀ b₀ (fun i => (hρ_d i).1)]
    change (((a₀ * p₀ + b₀ * (ρ_enc 2 2).re) : ℝ) : ℂ) = 1
    rw [hρ2_eq]
    have h1 : a₀ * p₀ + b₀ * (1 - p₀) = 1 := by
      dsimp only [a₀, b₀]; field_simp [hΔ_pos.ne']; ring
    rw [h1, Complex.ofReal_one]
  · rw [diagReadout_trace_mul a₀ b₀ (fun i => (hσ_d i).1)]
    change (((a₀ * p₁ + b₀ * (σ_enc 2 2).re) : ℝ) : ℂ) = 0
    rw [hσ2_eq]
    have h0 : a₀ * p₁ + b₀ * (1 - p₁) = 0 := by
      dsimp only [a₀, b₀]; field_simp [hΔ_pos.ne']; ring
    rw [h0, Complex.ofReal_zero]
  · rw [diagReadout_trace_mul a₁ b₁ (fun i => (hρ_d i).1)]
    change (((a₁ * p₀ + b₁ * (ρ_enc 2 2).re) : ℝ) : ℂ) = 0
    rw [hρ2_eq]
    have h0 : a₁ * p₀ + b₁ * (1 - p₀) = 0 := by
      dsimp only [a₁, b₁]; field_simp [hΔ_pos.ne']; ring
    rw [h0, Complex.ofReal_zero]
  · rw [diagReadout_trace_mul a₁ b₁ (fun i => (hσ_d i).1)]
    change (((a₁ * p₁ + b₁ * (σ_enc 2 2).re) : ℝ) : ℂ) = 1
    rw [hσ2_eq]
    have h1 : a₁ * p₁ + b₁ * (1 - p₁) = 1 := by
      dsimp only [a₁, b₁]; field_simp [hΔ_pos.ne']; ring
    rw [h1, Complex.ofReal_one]

private lemma coh_correction_dominance_bound {n : ℕ} (hn : 1 ≤ n)
    {τA τB : ℝ} (hτA : τA ≤ cohTailBound n) (hτB : τB ≤ cohTailBound n) :
    (2 : ℝ) * (τA + τA + τB + τB) ≤ cohDecodeZeta n / ((3 : ℝ) ^ n) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (2 : ℝ) * (τA + τA + τB + τB) ≤ 8 * cohTailBound n := by linarith
  refine le_trans h1 ((le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ n)).mpr ?_)
  unfold cohTailBound cohDecodeZeta
  have h3_le_4 : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hmul_le : 8 * ((2 : ℝ) ^ n * sepBaseR ^ (-10000 * (n : ℝ))) * (3 : ℝ) ^ n ≤
      8 * (8 : ℝ) ^ n * sepBaseR ^ (-10000 * (n : ℝ)) := by
    have h24 : (2 : ℝ) ^ n * (4 : ℝ) ^ n = (8 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    calc 8 * ((2 : ℝ) ^ n * sepBaseR ^ (-10000 * (n : ℝ))) * (3 : ℝ) ^ n
        = 8 * ((2 : ℝ) ^ n * (3 : ℝ) ^ n) * sepBaseR ^ (-10000 * (n : ℝ)) := by ring
      _ ≤ 8 * ((2 : ℝ) ^ n * (4 : ℝ) ^ n) * sepBaseR ^ (-10000 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3_le_4 (pow_nonneg zero_le_two n)) (by norm_num))
            (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)
      _ = 8 * (8 : ℝ) ^ n * sepBaseR ^ (-10000 * (n : ℝ)) := by rw [h24]
  refine le_trans hmul_le ?_
  rw [sepBaseR_rpow_eq_two_rpow, sepBaseR_rpow_eq_two_rpow]
  have h8_eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  have h8n_eq : (8 : ℝ) ^ n = (2 : ℝ) ^ (3 * (n : ℝ)) := by
    rw [h8_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (3 : ℝ)) n, ← Real.rpow_mul zero_le_two]
  rw [h8n_eq]
  conv_lhs => arg 1; arg 1; rw [h8_eq]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Exact `n → n` Coherent Three-Dimensional Conversion for Every Blocklength `n ≥ 1`**:
For every `n ≥ 1`, there exist a coherent three-dimensional encoder
`ℰ_n : CPTPMap (Fin n → Fin 3) (Fin 3)` and a corrected decoder
`𝒟_n : CPTPMap (Fin 3) (Fin n → Fin 3)` achieving zero-error conversion
`(𝒟_n ∘ ℰ_n)(A^{\otimes n}) = C^{\otimes n}` and
`(𝒟_n ∘ ℰ_n)(B^{\otimes n}) = D^{\otimes n}`. -/
theorem coherent_three_dim_exact_conversion_from_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
      (𝒟 : CPTPMap (Fin 3) (Fin n → Fin 3)),
      (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
        tensorPowerMat sepTargetY.state0 n ∧
      (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
        tensorPowerMat sepTargetY.state1 n := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨ℰ, w, τA, τB, R_A, R_B, hw_nn, _, hw_ub, hτA_nn, hτA_ub, hτB_nn, hτB_ub,
    hRA_psd, hRB_psd, hRA_tr, hRB_tr, henc_A, henc_B⟩ := exists_coherent_three_dim_encoder hn
  obtain ⟨Λ, hc₀_pos, hfloor, hΛ_ρ₀, hΛ_F⟩ :=
    exists_coherent_three_dim_padded_decoder hn hw_nn hw_ub
  let An := tensorPowerMat sepSourceX.state0 n
  let Bn := tensorPowerMat sepSourceX.state1 n
  let Cn := tensorPowerMat sepTargetY.state0 n
  let Dn := tensorPowerMat sepTargetY.state1 n
  let ρ₀ := ((1 - w : ℝ) : ℂ) • vecProj cohE0 + (w : ℂ) • vecProj cohE1
  let F_sig := vecProj (cohSignalF n)
  let ρ_enc := ℰ.apply An
  let σ_enc := ℰ.apply Bn
  have hAn_st : IsQuantumState An :=
    ⟨tensorPowerMat_posSemidef sepSourceX.h0.1 n,
      by dsimp only [An]; rw [tensorPowerMat_trace, sepSourceX.h0.2, one_pow]⟩
  have hBn_st : IsQuantumState Bn :=
    ⟨tensorPowerMat_posSemidef sepSourceX.h1.1 n,
      by dsimp only [Bn]; rw [tensorPowerMat_trace, sepSourceX.h1.2, one_pow]⟩
  have hCn_st : IsQuantumState Cn :=
    ⟨tensorPowerMat_posSemidef sepTargetY.h0.1 n,
      by dsimp only [Cn]; rw [tensorPowerMat_trace, sepTargetY.h0.2, one_pow]⟩
  have hDn_st : IsQuantumState Dn :=
    ⟨tensorPowerMat_posSemidef sepTargetY.h1.1 n,
      by dsimp only [Dn]; rw [tensorPowerMat_trace, sepTargetY.h1.2, one_pow]⟩
  have hρ_st : IsQuantumState ρ_enc := ℰ.apply_isQuantumState hAn_st
  have hσ_st : IsQuantumState σ_enc := ℰ.apply_isQuantumState hBn_st
  have htail_small : cohTailBound n ≤ 1 / 16 := by
    unfold cohTailBound; rw [sepBaseR_rpow_eq_two_rpow]
    have h1 : (2 : ℝ) ^ (100 * (-10000 * (n : ℝ))) ≤ (2 : ℝ) ^ (-(4 : ℝ) - (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) ^ n * (2 : ℝ) ^ (100 * (-10000 * (n : ℝ)))
        ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(4 : ℝ) - (n : ℝ)) := by
          rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (-(4 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ = 1 / 16 := by norm_num
  -- Bound `(ρ_enc 2 2).re ≤ 1 / 16` and `11 / 16 ≤ (σ_enc 2 2).re`:
  have hρ22 : (ρ_enc 2 2).re ≤ 1 / 16 := by
    have hρ₀_22 : ρ₀ 2 2 = 0 := by
      simp [ρ₀, cohE0, cohE1, vecProj_apply]
    have h22 := congr_arg Complex.re (congr_fun (congr_fun henc_A 2) 2)
    change (ρ₀ 2 2 - ρ_enc 2 2).re = (((τA : ℂ) • ρ₀ - R_A) 2 2).re at h22
    simp only [Matrix.sub_apply, Matrix.smul_apply, hρ₀_22, smul_zero, zero_sub,
      Complex.neg_re] at h22
    have heq : (ρ_enc 2 2).re = (R_A 2 2).re := neg_inj.mp h22
    obtain ⟨hRA_d, hRA_sum⟩ := posSemidef_fin3_diag_props hRA_psd
    rw [hRA_tr, Complex.ofReal_re] at hRA_sum
    have h0_nn : 0 ≤ (R_A 0 0).re := (hRA_d 0).2
    have h1_nn : 0 ≤ (R_A 1 1).re := (hRA_d 1).2
    have hle_τA : (R_A 2 2).re ≤ τA := by linarith
    rw [heq]; exact le_trans hle_τA (le_trans hτA_ub htail_small)
  have hσ22 : 11 / 16 ≤ (σ_enc 2 2).re := by
    have h1 : sepBaseR ^ (-(2.54 * (n : ℝ))) ≤ 1 / 8 :=
      sepBaseR_neg_le_eighth (by linarith : (1 / 2 : ℝ) ≤ 2.54 * (n : ℝ))
    have h2 : sepBaseR ^ (-(0.92 * (n : ℝ))) ≤ 1 / 8 :=
      sepBaseR_neg_le_eighth (by linarith : (1 / 2 : ℝ) ≤ 0.92 * (n : ℝ))
    have hrad : 3 / 4 ≤ 1 - sepBaseR ^ (-(2.54 * (n : ℝ))) - sepBaseR ^ (-(0.92 * (n : ℝ))) := by
      linarith
    have hF22 : (F_sig 2 2).re =
        1 - sepBaseR ^ (-(2.54 * (n : ℝ))) - sepBaseR ^ (-(0.92 * (n : ℝ))) := by
      dsimp only [F_sig, cohSignalF, sepUnitVec]
      simp only [vecProj_apply, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      exact Real.mul_self_sqrt (by linarith)
    have h22 := congr_arg Complex.re (congr_fun (congr_fun henc_B 2) 2)
    change (F_sig 2 2 - σ_enc 2 2).re = (((τB : ℂ) • F_sig - R_B) 2 2).re at h22
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h22
    have hRB2_nn : 0 ≤ (R_B 2 2).re := ((posSemidef_fin3_diag_props hRB_psd).1 2).2
    have h1mτB : 15 / 16 ≤ 1 - τB :=
      le_trans (by norm_num : (15 / 16 : ℝ) ≤ 1 - 1 / 16)
        (sub_le_sub_left (le_trans hτB_ub htail_small) 1)
    have hprod : (15 / 16 : ℝ) * (3 / 4) ≤ (1 - τB) * (F_sig 2 2).re :=
      mul_le_mul h1mτB (by rw [hF22]; exact hrad) (by norm_num) (by linarith)
    have hσ_eq : (σ_enc 2 2).re = (1 - τB) * (F_sig 2 2).re + (R_B 2 2).re := by linarith
    rw [hσ_eq]
    calc (11 / 16 : ℝ) ≤ (15 / 16) * (3 / 4) := by norm_num
      _ ≤ (1 - τB) * (F_sig 2 2).re := hprod
      _ ≤ (1 - τB) * (F_sig 2 2).re + (R_B 2 2).re := le_add_of_nonneg_right hRB2_nn
  obtain ⟨L₀, L₁, hL₀_h, hL₁_h, hL₀_lo, hL₀_hi, hL₁_lo, hL₁_hi, hL00, hL01, hL10, hL11⟩ :=
    exists_fin3_biorthogonal_readout hρ_st.1 hσ_st.1 hρ_st.2 hσ_st.2 hρ22 hσ22
  -- PSD residual decomposition of `Cn - Λ(ρ_enc)` and `Dn - Λ(σ_enc)`:
  let P₀_pos : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ := (τA : ℂ) • Cn
  let P₀_neg : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ := Λ.apply R_A
  let P₁_pos : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ := (τB : ℂ) • Dn
  let P₁_neg : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ := Λ.apply R_B
  have hP₀_pos : P₀_pos.PosSemidef := hCn_st.1.smul (ofReal_nonneg_c τA hτA_nn)
  have hP₀_neg : P₀_neg.PosSemidef := Λ.apply_posSemidef hRA_psd
  have hP₁_pos : P₁_pos.PosSemidef := hDn_st.1.smul (ofReal_nonneg_c τB hτB_nn)
  have hP₁_neg : P₁_neg.PosSemidef := Λ.apply_posSemidef hRB_psd
  have hΔ₀_eq : Cn - Λ.apply ρ_enc = P₀_pos - P₀_neg := by
    have hmap := congr_arg Λ.toLinearMap henc_A
    change Λ.apply (ρ₀ - ρ_enc) = Λ.apply ((τA : ℂ) • ρ₀ - R_A) at hmap
    have hsubL : Λ.apply (ρ₀ - ρ_enc) = Λ.apply ρ₀ - Λ.apply ρ_enc :=
      map_sub Λ.toLinearMap ρ₀ ρ_enc
    have hsubR : Λ.apply ((τA : ℂ) • ρ₀ - R_A) = (τA : ℂ) • Λ.apply ρ₀ - Λ.apply R_A := by
      rw [show Λ.apply ((τA : ℂ) • ρ₀ - R_A) = Λ.apply ((τA : ℂ) • ρ₀) - Λ.apply R_A from
        map_sub Λ.toLinearMap _ _, Λ.apply_smul]
    rw [hsubL, hsubR, hΛ_ρ₀] at hmap
    exact hmap
  have hΔ₁_eq : Dn - Λ.apply σ_enc = P₁_pos - P₁_neg := by
    have hmap := congr_arg Λ.toLinearMap henc_B
    change Λ.apply (F_sig - σ_enc) = Λ.apply ((τB : ℂ) • F_sig - R_B) at hmap
    have hsubL : Λ.apply (F_sig - σ_enc) = Λ.apply F_sig - Λ.apply σ_enc :=
      map_sub Λ.toLinearMap F_sig σ_enc
    have hsubR : Λ.apply ((τB : ℂ) • F_sig - R_B) = (τB : ℂ) • Λ.apply F_sig - Λ.apply R_B := by
      rw [show Λ.apply ((τB : ℂ) • F_sig - R_B) = Λ.apply ((τB : ℂ) • F_sig) - Λ.apply R_B from
        map_sub Λ.toLinearMap _ _, Λ.apply_smul]
    rw [hsubL, hsubR, hΛ_F] at hmap
    exact hmap
  have hP₀_pos_tr : P₀_pos.trace = (τA : ℂ) := by
    dsimp only [P₀_pos]; rw [Matrix.trace_smul, hCn_st.2, smul_eq_mul, mul_one]
  have hP₀_neg_tr : P₀_neg.trace = (τA : ℂ) := by
    dsimp only [P₀_neg]; rw [Λ.apply_trace, hRA_tr]
  have hP₁_pos_tr : P₁_pos.trace = (τB : ℂ) := by
    dsimp only [P₁_pos]; rw [Matrix.trace_smul, hDn_st.2, smul_eq_mul, mul_one]
  have hP₁_neg_tr : P₁_neg.trace = (τB : ℂ) := by
    dsimp only [P₁_neg]; rw [Λ.apply_trace, hRB_tr]
  have hdom : (2 : ℝ) * (P₀_pos.trace.re + P₀_neg.trace.re +
      P₁_pos.trace.re + P₁_neg.trace.re) ≤ cohDecodeZeta n / ((3 : ℝ) ^ n) := by
    rw [hP₀_pos_tr, hP₀_neg_tr, hP₁_pos_tr, hP₁_neg_tr, Complex.ofReal_re, Complex.ofReal_re]
    exact coh_correction_dominance_bound hn hτA_ub hτB_ub
  obtain ⟨𝒟, _, h𝒟_0, h𝒟_1⟩ :=
    choi_positive_floor_two_state_correction_of_psd_diff Λ hc₀_pos zero_le_two hfloor
      hL₀_h hL₁_h hL₀_lo hL₀_hi hL₁_lo hL₁_hi hL00 hL01 hL10 hL11
      hP₀_pos hP₀_neg hP₁_pos hP₁_neg hΔ₀_eq hΔ₁_eq
      (by rw [hP₀_pos_tr, hP₀_neg_tr]) (by rw [hP₁_pos_tr, hP₁_neg_tr]) hdom
  refine ⟨ℰ, 𝒟, ?_, ?_⟩
  · rw [CPTPMap.comp_apply]; exact h𝒟_0
  · rw [CPTPMap.comp_apply]; exact h𝒟_1

/-- **Coherent Three-Dimensional Quantum Memory Exact Equal-Length Conversion Theorem**:
There exists a threshold `N₀ ∈ ℕ` such that for all `n ≥ N₀`, `sepSourceX^{\otimes n}` converts
with zero error into `sepTargetY^{\otimes n}` via a single three-dimensional coherent quantum
memory `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem coherent_three_dim_exact_conversion :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
        (𝒟 : CPTPMap (Fin 3) (Fin n → Fin 3)),
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 n ∧
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 n :=
  ⟨1, fun _ hn => coherent_three_dim_exact_conversion_from_one hn⟩

/-- **Coherent Three-Dimensional Asymptotic Rate `Q_3(sepSourceX → sepTargetY) ≥ 1`**:
Rate `r = 1` is zero-error achievable from `sepSourceX` to `sepTargetY` through a single
three-dimensional coherent quantum memory `Fin 3`. -/
theorem coherent_three_dim_rate_ge_one :
    ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
      (1 : ℝ) ≤ (m : ℝ) / (n : ℝ) ∧
      ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
        (𝒟 : CPTPMap (Fin 3) (Fin m → Fin 3)),
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 m ∧
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 m := by
  intro N
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  obtain ⟨ℰ, 𝒟, h0, h1⟩ := coherent_three_dim_exact_conversion_from_one hn1
  exact ⟨n, le_max_left N 1, n, le_of_eq (div_self hn_pos.ne').symm, ℰ, 𝒟, h0, h1⟩

/-- **Coherent `M_3(ℂ)` vs. Direct-Sum `M_2(ℂ) ⊕ M_1(ℂ)` Strict Separation Theorem**:
On the exact same pair of faithful full-rank three-dimensional quantum experiments
`(sepSourceX, sepTargetY)`:
1. All four states `sepSourceX.state0`, `sepSourceX.state1`, `sepTargetY.state0`, and
   `sepTargetY.state1` are strictly positive definite (`IsFaithfulState`);
2. Via a single three-dimensional coherent quantum memory `Fin 3`, exact zero-error `n → n`
   conversion holds for all `n ≥ N₀` (rate `≥ 1`);
3. Via the `M_2(ℂ) ⊕ M_1(ℂ)` block-diagonal quantum memory (`K = 2, d = ![2, 1]`), every finitary
   zero-error conversion for `n ≥ 3` satisfies `(m : ℝ) / (n : ℝ) < 41 / 50 = 0.82`, and every
   asymptotically achievable rate `r` satisfies
   `r ≤ (1.27 + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50 < 1`. -/
theorem coherent_vs_block_diag_three_dim_separation :
    (IsFaithfulState sepSourceX.state0 ∧
     IsFaithfulState sepSourceX.state1 ∧
     IsFaithfulState sepTargetY.state0 ∧
     IsFaithfulState sepTargetY.state1) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
        (𝒟 : CPTPMap (Fin 3) (Fin n → Fin 3)),
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 n ∧
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 n) ∧
    (∀ {n m : ℕ}, 3 ≤ n →
      ∀ Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1],
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 m →
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 m →
        (m : ℝ) / (n : ℝ) < 41 / 50) ∧
    (∀ {r : ℝ},
      (∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
        r ≤ (m : ℝ) / (n : ℝ) ∧
        ∃ Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1],
          Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
            tensorPowerMat sepTargetY.state0 m ∧
          Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
            tensorPowerMat sepTargetY.state1 m) →
      r ≤ ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 ∧
      ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50 ∧
      (41 / 50 : ℝ) < 1) := by
  refine ⟨⟨sepSourceX_state0_faithful, sepSourceX_state1_faithful,
    sepTargetY_state0_faithful, sepTargetY_state1_faithful⟩,
    coherent_three_dim_exact_conversion,
    fun hn Ch h0 h1 => two_plus_one_finitary_rate_lt_82 hn Ch h0 h1,
    fun h_ach => ?_⟩
  obtain ⟨h1, h2⟩ := two_plus_one_asymptotic_rate_lt h_ach
  exact ⟨h1, h2, by norm_num⟩

end BlockDiagMemory
