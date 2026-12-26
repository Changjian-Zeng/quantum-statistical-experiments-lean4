module

public import QuantumCritical.CriticalDecoupling.LaurentBlackwell

/-!
# Fourteen-Dimensional Two-Sided Irreducible Quantum Experiment Pair (`FourteenDimNoCatalyst.lean`)

This module formalizes fourteen-dimensional example §§2–3 in full physical `CPTPMap` generality:
1. **Explicit 14D Full-Rank Noncommuting Pair `(X14, Y14)`**:
   Constructed on `Fin 14 = Fin (7 * 2)` from the 7-state grid experiments `expA7, expB7`,
   the noncommuting qubit experiment `expZ2`, the cross-block degenerate perturbation `ξ14 = 10^{-6}`
   on `X14`, and the `M14`-commuting degenerate-pair swap channel `prepY14CPTP` on `Y14`;
2. **Two-Sided Irreducibility (`isIrreducible_X14`, `isIrreducible_Y14`)**:
   Both `X14` and `Y14` have strictly trivial joint commutant (`ℂ • I_{14}`) and noncommuting states;
3. **All-Block Unassisted `n → n - 1` Convertibility (`exactConvertible_X14_pow_pred`)**:
   `X14^{⊗ n} → (expA7 ⊗ expZ2)^{⊗ n} → expA7^{⊗ n} ⊗ expZ2^{⊗ n} → expB7^{⊗ (n - 1)} ⊗ expZ2^{⊗ (n - 1)} → Y14^{⊗ (n - 1)}`
   for every `n ≥ 1`;
4. **Universal Finite-Dimensional Faithful Quantum Catalyst Impossibility (`no_faithful_catalytic_X14_Y14`)**:
   At `p = 1`, `Re Tr(X14_1 * M14) = Re Tr(Y14_1 * M14)` (`A(2) = B(2) = 512 / 729`), whereas at
   `p = 3` (`z = 2^3 = 8`), `Re Tr(X14_1 * M14^3) ≠ Re Tr(Y14_1 * M14^3)` (`A(8) - B(8) = 7 / 320 ≠ 0`).
   By Corollary 2b (`faithful_catalytic_moment_cancel`), `(X14^{⊗ n} ⊗ K) → (Y14^{⊗ n} ⊗ K)` is
   strictly impossible for ALL `n ≥ 1` and ANY finite-dimensional faithful quantum catalyst `K`,
   establishing `M(X14, Y14; n) = n - 1` (`∀ n ≥ 1`) with complete catalytic impossibility!
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumCritical

/-- Computable product-index equivalence `Fin 7 × Fin 2 ≃ Fin 14` (`7 * 2 = 14`). -/
def equiv14 : Fin 7 × Fin 2 ≃ Fin 14 := finProdFinEquiv

/-- Spectral exponent index `s(j, b) = j + b ∈ {0..7}` classifying `M14` eigenspaces (`1 ⊕ 2^6 ⊕ 1`). -/
def degSum14 (p : Fin 14) : ℕ :=
  (equiv14.symm p).1.val + (equiv14.symm p).2.val

/-- Basis states `u14 j = (j, 0)` and `v14 j = (j, 1)` in `Fin 14 = Fin (7 * 2)`. -/
def u14 (j : Fin 7) : Fin 14 := equiv14 (j, 0)
def v14 (j : Fin 7) : Fin 14 := equiv14 (j, 1)

/-- Involution on `Fin 7 × Fin 2` swapping the 6 degenerate pairs `(k, 1) ↔ (k + 1, 0)` (`k = 0..5`)
    and fixing the two simple endpoints `(0, 0)` and `(6, 1)`. -/
def swapDegPair : Fin 7 × Fin 2 → Fin 7 × Fin 2
  | (0, 1) => (1, 0)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 0)
  | (2, 0) => (1, 1)
  | (2, 1) => (3, 0)
  | (3, 0) => (2, 1)
  | (3, 1) => (4, 0)
  | (4, 0) => (3, 1)
  | (4, 1) => (5, 0)
  | (5, 0) => (4, 1)
  | (5, 1) => (6, 0)
  | (6, 0) => (5, 1)
  | x => x

lemma swapDegPair_involutive (x : Fin 7 × Fin 2) : swapDegPair (swapDegPair x) = x := by
  rcases x with ⟨j, b⟩
  fin_cases j <;> fin_cases b <;> rfl

/-- Computable 14D permutation equivalence `S` swapping all 6 degenerate eigenspace pairs of `M14`. -/
def swapDegEquiv : Fin 14 ≃ Fin 14 :=
  equiv14.symm.trans
    (({ toFun := swapDegPair
        invFun := swapDegPair
        left_inv := swapDegPair_involutive
        right_inv := swapDegPair_involutive } : (Fin 7 × Fin 2) ≃ (Fin 7 × Fin 2)).trans
      equiv14)

lemma swapDegEquiv_involutive (p : Fin 14) : swapDegEquiv (swapDegEquiv p) = p := by
  obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
  fin_cases j <;> fin_cases b <;> rfl

lemma swapDegEquiv_symm : swapDegEquiv.symm = swapDegEquiv := by
  apply Equiv.ext
  intro p
  apply swapDegEquiv.injective
  rw [Equiv.apply_symm_apply, swapDegEquiv_involutive]

lemma degSum14_swapDegEquiv (p : Fin 14) : degSum14 (swapDegEquiv p) = degSum14 p := by
  obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
  fin_cases j <;> fin_cases b <;> rfl

lemma swapDegEquiv_block_ne {p q : Fin 14} (hne : p ≠ q) (hsw : swapDegEquiv p = q) :
    (equiv14.symm p).1 ≠ (equiv14.symm q).1 := by
  subst hsw
  obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
  fin_cases j <;> fin_cases b
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact False.elim (hne rfl)

/-- Characterization of same-`degSum14` basis elements: `degSum14 q = degSum14 p` iff
    `q = p` or `q = swapDegEquiv p`! -/
lemma degSum14_eq_iff (p q : Fin 14) :
    degSum14 q = degSum14 p ↔ q = p ∨ q = swapDegEquiv p := by
  revert p q
  decide

lemma swapDegEquiv_u14_zero : swapDegEquiv (u14 0) = u14 0 := by decide

lemma swapDegEquiv_v14_six : swapDegEquiv (v14 6) = v14 6 := by decide

lemma swapDegEquiv_v14_lt6 {k : ℕ} (hk : k < 6) :
    swapDegEquiv (v14 ⟨k, by omega⟩) = u14 ⟨k + 1, by omega⟩ ∧
    swapDegEquiv (u14 ⟨k + 1, by omega⟩) = v14 ⟨k, by omega⟩ ∧
    swapDegEquiv (v14 ⟨k, by omega⟩) ≠ v14 ⟨k, by omega⟩ ∧
    swapDegEquiv (u14 ⟨k + 1, by omega⟩) ≠ u14 ⟨k + 1, by omega⟩ ∧
    v14 ⟨k, by omega⟩ ≠ u14 ⟨k + 1, by omega⟩ := by
  interval_cases k <;> decide +revert

lemma swapDegEquiv_u14_ne_v14 (j : Fin 7) :
    swapDegEquiv (u14 j) ≠ v14 j ∧ swapDegEquiv (v14 j) ≠ u14 j := by
  revert j; decide

lemma swapDegEquiv_u14_ne_u14_succ {k : ℕ} (hk : k < 6) :
    swapDegEquiv (u14 ⟨k, by omega⟩) ≠ u14 ⟨k + 1, by omega⟩ ∧
    swapDegEquiv (u14 ⟨k + 1, by omega⟩) ≠ u14 ⟨k, by omega⟩ := by
  interval_cases k <;> decide +revert

end QuantumCritical

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators Polynomial
open scoped ComplexConjugate ComplexOrder

private lemma ite_true14 {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false14 {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

/-! ## 1. Explicit Rational Coefficient Tables for `expA7`, `expB7`, and Qubit Factor `expZ2` -/

/-- Exact rational coefficients of `tildeA(z) = ((z + 2)^2 / 9)^3` for `j = 0..6`. -/
def aVec : Fin 7 → ℝ :=
  ![64 / 729, 64 / 243, 80 / 243, 160 / 729, 20 / 243, 4 / 243, 1 / 729]

/-- Exact rational coefficients of `tildeB(z) = tildeU(tildeU^2 - (1/1000) tildeH)` for `j = 0..6`. -/
def bVec7 : Fin 7 → ℝ :=
  ![7352 / 91125, 1654 / 6075, 10054 / 30375, 3919 / 18225, 5027 / 60750, 827 / 48600, 919 / 729000]

lemma tildeA_expand :
    tildeA = C (1 / 729 : ℝ) * X ^ 6 + C (4 / 243 : ℝ) * X ^ 5 + C (20 / 243 : ℝ) * X ^ 4 +
      C (160 / 729 : ℝ) * X ^ 3 + C (80 / 243 : ℝ) * X ^ 2 + C (64 / 243 : ℝ) * X +
      C (64 / 729 : ℝ) := by
  unfold tildeA
  rw [pow_succ tildeU 2, tildeU_sq_expand, tildeU_expand]
  calc (C (1 / 81 : ℝ) * X ^ 4 + C (8 / 81 : ℝ) * X ^ 3 + C (24 / 81 : ℝ) * X ^ 2 +
          C (32 / 81 : ℝ) * X + C (16 / 81 : ℝ)) *
        (C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ))
      = (C (1 / 81 : ℝ) * C (1 / 9)) * X ^ 6 +
        (C (1 / 81 : ℝ) * C (4 / 9) + C (8 / 81 : ℝ) * C (1 / 9)) * X ^ 5 +
        (C (1 / 81 : ℝ) * C (4 / 9) + C (8 / 81 : ℝ) * C (4 / 9) + C (24 / 81 : ℝ) * C (1 / 9)) * X ^ 4 +
        (C (8 / 81 : ℝ) * C (4 / 9) + C (24 / 81 : ℝ) * C (4 / 9) + C (32 / 81 : ℝ) * C (1 / 9)) * X ^ 3 +
        (C (24 / 81 : ℝ) * C (4 / 9) + C (32 / 81 : ℝ) * C (4 / 9) + C (16 / 81 : ℝ) * C (1 / 9)) * X ^ 2 +
        (C (32 / 81 : ℝ) * C (4 / 9) + C (16 / 81 : ℝ) * C (4 / 9)) * X +
        (C (16 / 81 : ℝ) * C (4 / 9)) := by ring
    _ = _ := by simp only [← C_mul, ← C_add]; norm_num

lemma tildeB_expand :
    tildeB = C (919 / 729000 : ℝ) * X ^ 6 + C (827 / 48600 : ℝ) * X ^ 5 +
      C (5027 / 60750 : ℝ) * X ^ 4 + C (3919 / 18225 : ℝ) * X ^ 3 +
      C (10054 / 30375 : ℝ) * X ^ 2 + C (1654 / 6075 : ℝ) * X +
      C (7352 / 91125 : ℝ) := by
  unfold tildeB eps14
  have hv0 : tildeU ^ 2 - C (1 / 1000 : ℝ) * tildeH =
      C (919 / 81000 : ℝ) * X ^ 4 + C (8729 / 81000 : ℝ) * X ^ 3 +
      C (1811 / 6750 : ℝ) * X ^ 2 + C (8729 / 20250 : ℝ) * X +
      C (3676 / 20250 : ℝ) := by
    rw [tildeU_sq_expand, tildeH_expand]
    calc (C (1 / 81 : ℝ) * X ^ 4 + C (8 / 81 : ℝ) * X ^ 3 + C (24 / 81 : ℝ) * X ^ 2 +
            C (32 / 81 : ℝ) * X + C (16 / 81 : ℝ)) -
          C (1 / 1000 : ℝ) *
            (X ^ 4 - C (9 : ℝ) * X ^ 3 + C (28 : ℝ) * X ^ 2 - C (36 : ℝ) * X + C 16)
        = (C (1 / 81 : ℝ) - C (1 / 1000 : ℝ)) * X ^ 4 +
          (C (8 / 81 : ℝ) + C (1 / 1000 : ℝ) * C 9) * X ^ 3 +
          (C (24 / 81 : ℝ) - C (1 / 1000 : ℝ) * C 28) * X ^ 2 +
          (C (32 / 81 : ℝ) + C (1 / 1000 : ℝ) * C 36) * X +
          (C (16 / 81 : ℝ) - C (1 / 1000 : ℝ) * C 16) := by ring
      _ = _ := by simp only [← C_mul, ← C_add, ← C_sub]; norm_num
  rw [hv0, tildeU_expand]
  calc (C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ)) *
        (C (919 / 81000 : ℝ) * X ^ 4 + C (8729 / 81000 : ℝ) * X ^ 3 +
          C (1811 / 6750 : ℝ) * X ^ 2 + C (8729 / 20250 : ℝ) * X +
          C (3676 / 20250 : ℝ))
      = (C (1 / 9 : ℝ) * C (919 / 81000)) * X ^ 6 +
        (C (1 / 9 : ℝ) * C (8729 / 81000) + C (4 / 9 : ℝ) * C (919 / 81000)) * X ^ 5 +
        (C (1 / 9 : ℝ) * C (1811 / 6750) + C (4 / 9 : ℝ) * C (8729 / 81000) + C (4 / 9 : ℝ) * C (919 / 81000)) * X ^ 4 +
        (C (1 / 9 : ℝ) * C (8729 / 20250) + C (4 / 9 : ℝ) * C (1811 / 6750) + C (4 / 9 : ℝ) * C (8729 / 81000)) * X ^ 3 +
        (C (1 / 9 : ℝ) * C (3676 / 20250) + C (4 / 9 : ℝ) * C (8729 / 20250) + C (4 / 9 : ℝ) * C (1811 / 6750)) * X ^ 2 +
        (C (4 / 9 : ℝ) * C (3676 / 20250) + C (4 / 9 : ℝ) * C (8729 / 20250)) * X +
        (C (4 / 9 : ℝ) * C (3676 / 20250)) := by ring
    _ = _ := by simp only [← C_mul, ← C_add]; norm_num

lemma tildeA_coeff_eq (j : Fin 7) : tildeA.coeff j.val = aVec j := by
  rw [tildeA_expand]
  fin_cases j <;>
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num [aVec]

lemma tildeB_coeff_eq (j : Fin 7) : tildeB.coeff j.val = bVec7 j := by
  rw [tildeB_expand]
  fin_cases j <;>
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num [bVec7]

lemma aVec_pos (j : Fin 7) : 0 < aVec j := by
  fin_cases j <;> norm_num [aVec]

lemma bVec7_pos (j : Fin 7) : 0 < bVec7 j := by
  fin_cases j <;> norm_num [bVec7]

lemma isFaithful_expA7 : IsFaithfulExperiment expA7 := by
  intro i
  fin_cases i
  · refine ⟨isPD_diagonal_real (fun j => ?_), ?_⟩
    · rw [tildeA_coeff_eq]; exact mul_pos (by positivity) (aVec_pos j)
    · simp only [expA7, Matrix.trace, Matrix.diag_apply, diagonal_apply_eq,
        tildeA_coeff_eq, Fin.sum_univ_seven]
      norm_num [aVec]
  · refine ⟨isPD_diagonal_real (fun j => ?_), ?_⟩
    · rw [tildeA_coeff_eq]; exact aVec_pos j
    · simp only [expA7, Matrix.trace, Matrix.diag_apply, diagonal_apply_eq,
        tildeA_coeff_eq, Fin.sum_univ_seven]
      norm_num [aVec]

lemma isFaithful_expB7 : IsFaithfulExperiment expB7 := by
  intro i
  fin_cases i
  · refine ⟨isPD_diagonal_real (fun j => ?_), ?_⟩
    · rw [tildeB_coeff_eq]; exact mul_pos (by positivity) (bVec7_pos j)
    · simp only [expB7, Matrix.trace, Matrix.diag_apply, diagonal_apply_eq,
        tildeB_coeff_eq, Fin.sum_univ_seven]
      norm_num [bVec7]
  · refine ⟨isPD_diagonal_real (fun j => ?_), ?_⟩
    · rw [tildeB_coeff_eq]; exact bVec7_pos j
    · simp only [expB7, Matrix.trace, Matrix.diag_apply, diagonal_apply_eq,
        tildeB_coeff_eq, Fin.sum_univ_seven]
      norm_num [bVec7]

/-- Noncommuting faithful qubit experiment `expZ2` (`h = 1/3, η = 1/10, c = 1/√3`). -/
def expZ2 : Experiment 2 2 :=
  ![ !![(1 / 9 : ℂ), (1 / 15 : ℂ); (1 / 15 : ℂ), (8 / 9 : ℂ)],
     !![(1 / 3 : ℂ), (1 / 10 : ℂ); (1 / 10 : ℂ), (2 / 3 : ℂ)] ]

lemma isFaithful_expZ2 : IsFaithfulExperiment expZ2 := by
  intro i
  fin_cases i
  · refine ⟨isPD_of_strictDiagDom (δ := 1 / 100) ?_ (by norm_num) ?_, ?_⟩
    · ext r c; fin_cases r <;> fin_cases c <;> simp [expZ2]
    · intro r; fin_cases r <;> simp [expZ2, Fin.sum_univ_two] <;> norm_num
    · simp [expZ2, Matrix.trace, Fin.sum_univ_two]; norm_num
  · refine ⟨isPD_of_strictDiagDom (δ := 1 / 100) ?_ (by norm_num) ?_, ?_⟩
    · ext r c; fin_cases r <;> fin_cases c <;> simp [expZ2]
    · intro r; fin_cases r <;> simp [expZ2, Fin.sum_univ_two] <;> norm_num
    · simp [expZ2, Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Diagonal 7D Riccati operator `M7 = diag_{j=0}^6 (2^j / 8)`. -/
def m7Real (j : Fin 7) : ℝ := (2 : ℝ) ^ j.val / 8

def M7 : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.diagonal (fun j => ((m7Real j : ℝ) : ℂ))

lemma isPD_M7 : IsPD M7 :=
  isPD_diagonal_real (fun j => by unfold m7Real; positivity)

lemma M7_riccati_A : M7 * expA7 1 * M7 = expA7 0 := by
  dsimp only [M7, expA7]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  simp only [← Complex.ofReal_mul]
  congr 1; unfold m7Real
  have h2 : (2 : ℝ) ^ j.val * (2 : ℝ) ^ j.val = (4 : ℝ) ^ j.val := by
    rw [← mul_pow]; norm_num
  calc ((2 : ℝ) ^ j.val / 8) * tildeA.coeff j.val * ((2 : ℝ) ^ j.val / 8)
      = ((2 : ℝ) ^ j.val * (2 : ℝ) ^ j.val) / 64 * tildeA.coeff j.val := by ring
    _ = (4 : ℝ) ^ j.val / 64 * tildeA.coeff j.val := by rw [h2]

lemma M7_riccati_B : M7 * expB7 1 * M7 = expB7 0 := by
  dsimp only [M7, expB7]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  simp only [← Complex.ofReal_mul]
  congr 1; unfold m7Real
  have h2 : (2 : ℝ) ^ j.val * (2 : ℝ) ^ j.val = (4 : ℝ) ^ j.val := by
    rw [← mul_pow]; norm_num
  calc ((2 : ℝ) ^ j.val / 8) * tildeB.coeff j.val * ((2 : ℝ) ^ j.val / 8)
      = ((2 : ℝ) ^ j.val * (2 : ℝ) ^ j.val) / 64 * tildeB.coeff j.val := by ring
    _ = (4 : ℝ) ^ j.val / 64 * tildeB.coeff j.val := by rw [h2]

/-- Diagonal 2D Riccati operator `MZ = (1 / √3) * diag(1, 2)`. -/
def mZReal (b : Fin 2) : ℝ := (2 : ℝ) ^ b.val / Real.sqrt 3

def MZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun b => ((mZReal b : ℝ) : ℂ))

lemma isPD_MZ : IsPD MZ :=
  isPD_diagonal_real (fun b => by unfold mZReal; positivity)

lemma MZ_riccati : MZ * expZ2 1 * MZ = expZ2 0 := by
  have hs3 : (Real.sqrt 3 : ℝ) * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [MZ, mZReal, expZ2, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, pow_zero, pow_one]
  · have h : ((1 / Real.sqrt 3 : ℝ) : ℂ) * (1 / 3 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) =
        ((((1 / Real.sqrt 3) * (1 / Real.sqrt 3) * (1 / 3) : ℝ)) : ℂ) := by push_cast; ring
    have h2 : (1 / 9 : ℂ) = (((1 / 9 : ℝ)) : ℂ) := by push_cast; norm_num
    rw [h, h2]; congr 1
    calc (1 / Real.sqrt 3) * (1 / Real.sqrt 3) * (1 / 3 : ℝ)
        = 1 / (Real.sqrt 3 * Real.sqrt 3) * (1 / 3) := by ring
      _ = 1 / 9 := by rw [hs3]; norm_num
  · have h : ((1 / Real.sqrt 3 : ℝ) : ℂ) * (1 / 10 : ℂ) * ((2 / Real.sqrt 3 : ℝ) : ℂ) =
        ((((1 / Real.sqrt 3) * (2 / Real.sqrt 3) * (1 / 10) : ℝ)) : ℂ) := by push_cast; ring
    have h2 : (1 / 15 : ℂ) = (((1 / 15 : ℝ)) : ℂ) := by push_cast; norm_num
    rw [h, h2]; congr 1
    calc (1 / Real.sqrt 3) * (2 / Real.sqrt 3) * (1 / 10 : ℝ)
        = 2 / (Real.sqrt 3 * Real.sqrt 3) * (1 / 10) := by ring
      _ = 1 / 15 := by rw [hs3]; norm_num
  · have h : ((2 / Real.sqrt 3 : ℝ) : ℂ) * (1 / 10 : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) =
        ((((2 / Real.sqrt 3) * (1 / Real.sqrt 3) * (1 / 10) : ℝ)) : ℂ) := by push_cast; ring
    have h2 : (1 / 15 : ℂ) = (((1 / 15 : ℝ)) : ℂ) := by push_cast; norm_num
    rw [h, h2]; congr 1
    calc (2 / Real.sqrt 3) * (1 / Real.sqrt 3) * (1 / 10 : ℝ)
        = 2 / (Real.sqrt 3 * Real.sqrt 3) * (1 / 10) := by ring
      _ = 1 / 15 := by rw [hs3]; norm_num
  · have h : ((2 / Real.sqrt 3 : ℝ) : ℂ) * (2 / 3 : ℂ) * ((2 / Real.sqrt 3 : ℝ) : ℂ) =
        ((((2 / Real.sqrt 3) * (2 / Real.sqrt 3) * (2 / 3) : ℝ)) : ℂ) := by push_cast; ring
    have h2 : (8 / 9 : ℂ) = (((8 / 9 : ℝ)) : ℂ) := by push_cast; norm_num
    rw [h, h2]; congr 1
    calc (2 / Real.sqrt 3) * (2 / Real.sqrt 3) * (2 / 3 : ℝ)
        = 4 / (Real.sqrt 3 * Real.sqrt 3) * (2 / 3) := by ring
      _ = 8 / 9 := by rw [hs3]; norm_num

/-! ## 2. 14D Riccati Operator `M14`, `X14`, and `Y14` -/

/-- Joint 14D diagonal Riccati operator `M14 = M7 ⊗ₘ MZ` on `Fin 14 = Fin (7 * 2)`. -/
def M14 : Matrix (Fin 14) (Fin 14) ℂ := M7 ⊗ₘ MZ

lemma isPD_M14 : IsPD M14 := isPD_matTensor isPD_M7 isPD_MZ

def m14Real (p : Fin 14) : ℝ :=
  (2 : ℝ) ^ (degSum14 p) / (8 * Real.sqrt 3)

lemma M14_eq_diagonal : M14 = Matrix.diagonal (fun p : Fin 14 => ((m14Real p : ℝ) : ℂ)) := by
  ext p q
  unfold M14 M7 MZ
  rw [matTensor_apply]
  change (Matrix.diagonal fun j => ((m7Real j : ℝ) : ℂ)) (equiv14.symm p).1 (equiv14.symm q).1 *
      (Matrix.diagonal fun b => ((mZReal b : ℝ) : ℂ)) (equiv14.symm p).2 (equiv14.symm q).2 =
    (Matrix.diagonal fun r => ((m14Real r : ℝ) : ℂ)) p q
  by_cases hpq : p = q
  · subst hpq
    simp only [diagonal_apply_eq, m7Real, mZReal, m14Real, degSum14, ← Complex.ofReal_mul]
    congr 1
    rw [pow_add]; ring
  · rw [Matrix.diagonal_apply_ne _ hpq]
    have hne : (equiv14.symm p).1 ≠ (equiv14.symm q).1 ∨
        (equiv14.symm p).2 ≠ (equiv14.symm q).2 := by
      by_contra h
      push Not at h
      exact hpq (equiv14.symm.injective (Prod.ext h.1 h.2))
    rcases hne with h1 | h2
    · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]
    · rw [Matrix.diagonal_apply_ne _ h2, mul_zero]

lemma m14Real_inj_iff (p q : Fin 14) : m14Real p = m14Real q ↔ degSum14 p = degSum14 q := by
  constructor
  · intro h
    unfold m14Real at h
    have hd : (0 : ℝ) < 8 * Real.sqrt 3 := by positivity
    have hpow : (2 : ℝ) ^ (degSum14 p) = (2 : ℝ) ^ (degSum14 q) :=
      (div_left_inj₀ (ne_of_gt hd)).mp h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt) hpow
    · exact ne_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt) hpow
  · intro h; simp [m14Real, h]

lemma m14Real_swapDegEquiv (p : Fin 14) : m14Real (swapDegEquiv p) = m14Real p := by
  simp [m14Real, degSum14_swapDegEquiv]

/-- Perturbation amplitude `ξ14 = 10^{-6}` on the 6 degenerate adjacent pairs `(v_k, u_{k+1})`. -/
def ξ14 : ℝ := 1 / 1000000

/-- Symmetric real cross-block matrix adding `ξ14` to every degenerate pair `(v_k, u_{k+1})`. -/
def ξ14Mat : Matrix (Fin 14) (Fin 14) ℂ :=
  Matrix.of fun p q => if p ≠ q ∧ swapDegEquiv p = q then ((ξ14 : ℝ) : ℂ) else 0

lemma isHermitian_ξ14Mat : ξ14Mat.IsHermitian := by
  ext p q
  simp only [ξ14Mat, conjTranspose_apply, Matrix.of_apply]
  have hiff : (q ≠ p ∧ swapDegEquiv q = p) ↔ (p ≠ q ∧ swapDegEquiv p = q) := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1.symm, by rw [← h2, swapDegEquiv_involutive]⟩
    · exact ⟨h1.symm, by rw [← h2, swapDegEquiv_involutive]⟩
  by_cases h : p ≠ q ∧ swapDegEquiv p = q
  · rw [ite_true14 (hiff.mpr h), ite_true14 h, RCLike.star_def, Complex.conj_ofReal]
  · have hn : ¬ (q ≠ p ∧ swapDegEquiv q = p) := fun h' => h (hiff.mp h')
    rw [ite_false14 hn, ite_false14 h, star_zero]

/-- Base density matrix `ρ14 = (expA7 1 ⊗ₘ expZ2 1) + ξ14Mat` of the 14D source experiment `X14`. -/
def ρ14 : Matrix (Fin 14) (Fin 14) ℂ :=
  (expA7 1 ⊗ₘ expZ2 1) + ξ14Mat

/-- **Explicit 14D Two-Sided Irreducible Source Experiment `X14 = (M14 ρ14 M14, ρ14)`**. -/
def X14 : Experiment 2 14 :=
  ![ M14 * ρ14 * M14, ρ14 ]

/-- Target preparation CPTP channel `Φ_Y(D) = (2/3) D + (1/3) S D S^*` on `Fin 14`. -/
def prepY14CPTP : CPTPMap 14 14 :=
  CPTPMap.convexComb (CPTPMap.id 14) (CPTPMap.ofEquiv swapDegEquiv)
    (1 / 3) (by norm_num) (by norm_num)

/-- **Explicit 14D Two-Sided Irreducible Target Experiment `Y14 = Φ_Y(expB7 ⊗ₑ expZ2)`**. -/
def Y14 : Experiment 2 14 := fun i =>
  prepY14CPTP.apply ((expB7 ⊗ₑ expZ2) i)

lemma Y14_apply_eq (i : Fin 2) :
    Y14 i = ((2 / 3 : ℂ)) • ((expB7 ⊗ₑ expZ2) i) +
      ((1 / 3 : ℂ)) • (CPTPMap.ofEquiv swapDegEquiv).apply ((expB7 ⊗ₑ expZ2) i) := by
  unfold Y14 prepY14CPTP
  rw [CPTPMap.convexComb_apply, CPTPMap.id_apply]
  have h1 : (((1 - (1 / 3 : ℝ)) : ℝ) : ℂ) = (2 / 3 : ℂ) := by push_cast; norm_num
  have h2 : (((1 / 3 : ℝ) : ℝ) : ℂ) = (1 / 3 : ℂ) := by push_cast; norm_num
  rw [h1, h2]

lemma ofEquiv_swapDeg_conj_M14 (A : Matrix (Fin 14) (Fin 14) ℂ) :
    M14 * ((CPTPMap.ofEquiv swapDegEquiv).apply A) * M14 =
      (CPTPMap.ofEquiv swapDegEquiv).apply (M14 * A * M14) := by
  rw [M14_eq_diagonal]
  ext p q
  simp only [CPTPMap.ofEquiv_apply, swapDegEquiv_symm, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, m14Real_swapDegEquiv]

lemma M14_riccati_X14 : M14 * X14 1 * M14 = X14 0 := rfl

lemma M14_riccati_Y14 : M14 * Y14 1 * M14 = Y14 0 := by
  rw [Y14_apply_eq 1, Y14_apply_eq 0]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hBZ : M14 * ((expB7 ⊗ₑ expZ2) 1) * M14 = (expB7 ⊗ₑ expZ2) 0 := by
    unfold M14 expTensor
    rw [matTensor_mul, matTensor_mul, M7_riccati_B, MZ_riccati]
  rw [ofEquiv_swapDeg_conj_M14, hBZ]

/-! ## 3. Faithfulness (`IsFaithfulExperiment`) of `X14` and `Y14` -/

lemma isPD_ρ14 : IsPD ρ14 := by
  refine isPD_of_strictDiagDom (δ := 1 / 10000) ?_ (by norm_num) ?_
  · exact (isHermitian_matTensor (isFaithful_expA7 1).1.1 (isFaithful_expZ2 1).1.1).add
      isHermitian_ξ14Mat
  · intro p
    obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
    have htri : ∑ q ∈ Finset.univ.erase (equiv14 (j, b)),
        ‖ρ14 (equiv14 (j, b)) q‖ ≤
        (∑ q ∈ Finset.univ.erase (equiv14 (j, b)),
          ‖(expA7 1 ⊗ₘ expZ2 1) (equiv14 (j, b)) q‖) +
        (∑ q ∈ Finset.univ.erase (equiv14 (j, b)),
          ‖ξ14Mat (equiv14 (j, b)) q‖) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ => norm_add_le _ _
    let b_opp : Fin 2 := 1 - b
    have hb_ne : b_opp ≠ b := by fin_cases b <;> decide
    let q_opp : Fin 14 := equiv14 (j, b_opp)
    have hq_opp_ne : q_opp ≠ equiv14 (j, b) :=
      fun h => hb_ne (Prod.mk.inj (equiv14.injective h)).2
    have hsum1 : ∑ q ∈ Finset.univ.erase (equiv14 (j, b)),
        ‖(expA7 1 ⊗ₘ expZ2 1) (equiv14 (j, b)) q‖ = aVec j / 10 := by
      rw [Finset.sum_eq_single q_opp]
      · dsimp only [q_opp, equiv14, expA7]
        rw [matTensor_apply]
        simp only [Equiv.symm_apply_apply, diagonal_apply_eq, tildeA_coeff_eq]
        have hZ : expZ2 1 b b_opp = (1 / 10 : ℂ) := by
          fin_cases b <;> simp [b_opp, expZ2]
        rw [hZ]
        have ha_nn : 0 ≤ aVec j / 10 := le_of_lt (div_pos (aVec_pos j) (by norm_num))
        have hc : ((aVec j : ℝ) : ℂ) * (1 / 10 : ℂ) = ((aVec j / 10 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg ha_nn]
      · intro q hq hq_ne
        obtain ⟨⟨j₂, b₂⟩, rfl⟩ := equiv14.surjective q
        dsimp only [equiv14] at hq hq_ne ⊢
        rw [matTensor_apply]
        simp only [Equiv.symm_apply_apply]
        by_cases hj : j = j₂
        · subst hj
          have hb2 : b₂ ≠ b := fun h => (Finset.ne_of_mem_erase hq) (by rw [h])
          have hb2_opp : b₂ = b_opp := by fin_cases b <;> fin_cases b₂ <;> simp [b_opp] at hb2 hq_ne ⊢
          exact False.elim (hq_ne (by simp [q_opp, equiv14, hb2_opp]))
        · dsimp only [expA7]
          rw [Matrix.diagonal_apply_ne _ hj, zero_mul, norm_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_erase.mpr ⟨hq_opp_ne, Finset.mem_univ _⟩))
    have hsum2 : ∑ q ∈ Finset.univ.erase (equiv14 (j, b)),
        ‖ξ14Mat (equiv14 (j, b)) q‖ ≤ ξ14 := by
      let q_sw := swapDegEquiv (equiv14 (j, b))
      by_cases hsw : q_sw = equiv14 (j, b)
      · have hz : ∑ q ∈ Finset.univ.erase (equiv14 (j, b)),
            ‖ξ14Mat (equiv14 (j, b)) q‖ = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : equiv14 (j, b) ≠ q := (Finset.ne_of_mem_erase hq).symm
          have hnot_eq : ¬ (equiv14 (j, b) ≠ q ∧ swapDegEquiv (equiv14 (j, b)) = q) := by
            rintro ⟨_, h2⟩; exact hne (hsw.symm.trans h2)
          simp only [ξ14Mat, Matrix.of_apply, ite_false14 hnot_eq, norm_zero]
        rw [hz]; unfold ξ14; norm_num
      · rw [Finset.sum_eq_single q_sw]
        · have hcond : equiv14 (j, b) ≠ q_sw ∧ swapDegEquiv (equiv14 (j, b)) = q_sw :=
            ⟨Ne.symm hsw, rfl⟩
          simp only [ξ14Mat, Matrix.of_apply, ite_true14 hcond, Complex.norm_real]
          unfold ξ14; norm_num
        · intro q _ hq_ne
          have hnot_eq : ¬ (equiv14 (j, b) ≠ q ∧ swapDegEquiv (equiv14 (j, b)) = q) :=
            fun h => hq_ne h.2.symm
          simp only [ξ14Mat, Matrix.of_apply, ite_false14 hnot_eq, norm_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_erase.mpr ⟨hsw, Finset.mem_univ _⟩))
    have hdiag : (ρ14 (equiv14 (j, b)) (equiv14 (j, b))).re =
        aVec j * (if b = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)) := by
      have hξ0 : ξ14Mat (equiv14 (j, b)) (equiv14 (j, b)) = 0 := by
        simp [ξ14Mat]
      rw [ρ14, Matrix.add_apply, hξ0, add_zero]
      dsimp only [equiv14]
      rw [matTensor_apply]
      simp only [Equiv.symm_apply_apply, expA7, diagonal_apply_eq, tildeA_coeff_eq]
      fin_cases b
      · change (((aVec j : ℝ) : ℂ) * expZ2 1 0 0).re =
          aVec j * (if (0 : Fin 2) = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ))
        simp [expZ2]
      · change (((aVec j : ℝ) : ℂ) * expZ2 1 1 1).re =
          aVec j * (if (1 : Fin 2) = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ))
        simp [expZ2]
    rw [hdiag]
    have hstrict : (1 / 10000 : ℝ) + (aVec j / 10 + ξ14) ≤
        aVec j * (if b = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)) := by
      fin_cases j <;> fin_cases b <;> norm_num [aVec, ξ14]
    linarith

/-- **fourteen-dimensional example Faithfulness of `X14`**: both states of `X14` are strictly positive definite density matrices. -/
theorem isFaithful_X14 : IsFaithfulExperiment X14 := by
  have htr_ξ : Matrix.trace ξ14Mat = 0 := by
    simp [Matrix.trace, ξ14Mat]
  have htr_MξM : Matrix.trace (M14 * ξ14Mat * M14) = 0 := by
    rw [M14_eq_diagonal]
    simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_diagonal, ξ14Mat]
  intro i
  fin_cases i
  · change IsFaithfulState (M14 * ρ14 * M14)
    refine ⟨?_, ?_⟩
    · have hM14inv : matPow isPD_M14.1 (-1) * M14 = 1 := matPow_inv_mul_self isPD_M14
      exact isPD_conj_hermitian_inv isPD_M14.1 hM14inv isPD_ρ14
    · have hexp : M14 * ρ14 * M14 = (expA7 0 ⊗ₘ expZ2 0) + M14 * ξ14Mat * M14 := by
        unfold ρ14
        simp only [Matrix.mul_add, Matrix.add_mul]
        congr 1
        unfold M14
        rw [matTensor_mul, matTensor_mul, M7_riccati_A, MZ_riccati]
      rw [hexp, Matrix.trace_add, htr_MξM, add_zero, matTensor_trace,
        (isFaithful_expA7 0).2, (isFaithful_expZ2 0).2, mul_one]
  · change IsFaithfulState ρ14
    refine ⟨isPD_ρ14, ?_⟩
    unfold ρ14
    rw [Matrix.trace_add, htr_ξ, add_zero, matTensor_trace,
      (isFaithful_expA7 1).2, (isFaithful_expZ2 1).2, mul_one]

/-- **fourteen-dimensional example Faithfulness of `Y14`**: both states of `Y14` are strictly positive definite density matrices. -/
theorem isFaithful_Y14 : IsFaithfulExperiment Y14 := by
  intro i
  refine ⟨?_, ?_⟩
  · rw [Y14_apply_eq i]
    have hD_pd : IsPD ((expB7 ⊗ₑ expZ2) i) :=
      isPD_matTensor (isFaithful_expB7 i).1 (isFaithful_expZ2 i).1
    have hS_psd : IsPSD ((CPTPMap.ofEquiv swapDegEquiv).apply ((expB7 ⊗ₑ expZ2) i)) :=
      (CPTPMap.ofEquiv swapDegEquiv).map_psd hD_pd.isPSD
    have h1 : (((2 / 3 : ℝ) : ℂ)) = (2 / 3 : ℂ) := by push_cast; norm_num
    have h2 : (((1 / 3 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by push_cast; norm_num
    rw [← h1, ← h2]
    exact (hD_pd.smul_real (by norm_num : (0 : ℝ) < 2 / 3)).add_isPSD
      (hS_psd.smul_real (by norm_num : (0 : ℝ) ≤ 1 / 3))
  · unfold Y14
    rw [prepY14CPTP.map_trace]
    exact ((isValidExperiment_tensor isFaithful_expB7.isValid isFaithful_expZ2.isValid) i).2

/-! ## 4. Two-Sided Irreducibility (`IsIrreducibleExperiment`) of `X14` and `Y14` -/

/-- Any matrix commuting with `M14` vanishes between basis vectors of distinct `degSum14`. -/
lemma zero_of_commute_M14_ne_degSum {A : Matrix (Fin 14) (Fin 14) ℂ}
    (hAM : A * M14 = M14 * A) {p q : Fin 14} (hne : degSum14 p ≠ degSum14 q) :
    A p q = 0 := by
  have hpq := congrFun (congrFun hAM p) q
  rw [M14_eq_diagonal] at hpq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hpq
  have hdiff : A p q * (((m14Real q : ℝ) : ℂ) - ((m14Real p : ℝ) : ℂ)) = 0 := by
    linear_combination hpq
  have hm_ne : ((m14Real q : ℝ) : ℂ) - ((m14Real p : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hreal : m14Real q = m14Real p := Complex.ofReal_injective (sub_eq_zero.mp h0)
    exact hne ((m14Real_inj_iff p q).mp hreal.symm)
  exact (mul_eq_zero.mp hdiff).resolve_right hm_ne

/-- **fourteen-dimensional example Theorem 1a (`X14` Irreducibility)**:
    `X14` is irreducible: any `14 × 14` matrix commuting with both `X14 0` and `X14 1` is scalar! -/
theorem isIrreducible_X14 : IsIrreducibleExperiment X14 := by
  intro A hA
  have hAM : A * M14 = M14 * A :=
    commute_riccati_of_commute_pair (isFaithful_X14 0).1.1 isPD_ρ14 isPD_M14 M14_riccati_X14
      A (hA 0) (hA 1)
  have hAρ : A * ρ14 = ρ14 * A := hA 1
  let α : ℂ := A (u14 0) (u14 0)
  have hmul_L : ∀ p r : Fin 14,
      (A * ρ14) p r =
        if swapDegEquiv p = p then A p p * ρ14 p r
        else A p p * ρ14 p r + A p (swapDegEquiv p) * ρ14 (swapDegEquiv p) r := by
    intro p r
    rw [Matrix.mul_apply]
    by_cases hsw : swapDegEquiv p = p
    · rw [ite_true14 hsw]
      refine Finset.sum_eq_single p (fun q _ hqp => ?_) (fun hm => False.elim (hm (Finset.mem_univ _)))
      have hdeg : degSum14 p ≠ degSum14 q := by
        intro heq
        rcases (degSum14_eq_iff p q).mp heq.symm with rfl | hq
        · exact hqp rfl
        · exact hqp (hq.trans hsw)
      rw [zero_of_commute_M14_ne_degSum hAM hdeg, zero_mul]
    · rw [ite_false14 hsw, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      congr 1
      rw [Finset.sum_eq_single (swapDegEquiv p)]
      · intro q hq hq_sw
        have hqp : q ≠ p := Finset.ne_of_mem_erase hq
        have hdeg : degSum14 p ≠ degSum14 q := by
          intro heq
          rcases (degSum14_eq_iff p q).mp heq.symm with h1 | h2
          · exact hqp h1
          · exact hq_sw h2
        rw [zero_of_commute_M14_ne_degSum hAM hdeg, zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_erase.mpr ⟨hsw, Finset.mem_univ _⟩))
  have hmul_R : ∀ p r : Fin 14,
      (ρ14 * A) p r =
        if swapDegEquiv r = r then ρ14 p r * A r r
        else ρ14 p r * A r r + ρ14 p (swapDegEquiv r) * A (swapDegEquiv r) r := by
    intro p r
    rw [Matrix.mul_apply]
    by_cases hsw : swapDegEquiv r = r
    · rw [ite_true14 hsw]
      refine Finset.sum_eq_single r (fun q _ hqr => ?_) (fun hm => False.elim (hm (Finset.mem_univ _)))
      have hdeg : degSum14 q ≠ degSum14 r := by
        intro heq
        rcases (degSum14_eq_iff r q).mp heq with rfl | hq
        · exact hqr rfl
        · exact hqr (hq.trans hsw)
      rw [zero_of_commute_M14_ne_degSum hAM hdeg, mul_zero]
    · rw [ite_false14 hsw, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      rw [Finset.sum_eq_single (swapDegEquiv r)]
      · intro q hq hq_sw
        have hqr : q ≠ r := Finset.ne_of_mem_erase hq
        have hdeg : degSum14 q ≠ degSum14 r := by
          intro heq
          rcases (degSum14_eq_iff r q).mp heq with h1 | h2
          · exact hqr h1
          · exact hq_sw h2
        rw [zero_of_commute_M14_ne_degSum hAM hdeg, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_erase.mpr ⟨hsw, Finset.mem_univ _⟩))
  have hξ_zero_of_not : ∀ {p q : Fin 14}, ¬ (p ≠ q ∧ swapDegEquiv p = q) → ξ14Mat p q = 0 :=
    fun h => by simp only [ξ14Mat, Matrix.of_apply, ite_false14 h]
  have hρ_uv : ∀ j : Fin 7, ρ14 (u14 j) (v14 j) = ((aVec j / 10 : ℝ) : ℂ) ∧
      ρ14 (v14 j) (u14 j) = ((aVec j / 10 : ℝ) : ℂ) := by
    intro j
    have hξ1 : ξ14Mat (u14 j) (v14 j) = 0 :=
      hξ_zero_of_not (fun h => (swapDegEquiv_u14_ne_v14 j).1 h.2)
    have hξ2 : ξ14Mat (v14 j) (u14 j) = 0 :=
      hξ_zero_of_not (fun h => (swapDegEquiv_u14_ne_v14 j).2 h.2)
    have hZ01 : expZ2 1 0 1 = (1 / 10 : ℂ) := by simp [expZ2]
    have hZ10 : expZ2 1 1 0 = (1 / 10 : ℂ) := by simp [expZ2]
    constructor
    · rw [ρ14, Matrix.add_apply, hξ1, add_zero]
      dsimp only [u14, v14, equiv14]
      rw [matTensor_apply]
      simp only [Equiv.symm_apply_apply, expA7, diagonal_apply_eq, tildeA_coeff_eq, hZ01]
      push_cast; ring
    · rw [ρ14, Matrix.add_apply, hξ2, add_zero]
      dsimp only [u14, v14, equiv14]
      rw [matTensor_apply]
      simp only [Equiv.symm_apply_apply, expA7, diagonal_apply_eq, tildeA_coeff_eq, hZ10]
      push_cast; ring
  have hρ_uv_ne : ∀ j : Fin 7, ((aVec j / 10 : ℝ) : ℂ) ≠ 0 := fun j => by
    exact_mod_cast ne_of_gt (div_pos (aVec_pos j) (by norm_num))
  have hρ_uu_zero : ∀ (k : ℕ) (hk : k < 6),
      ρ14 (u14 ⟨k, by omega⟩) (u14 ⟨k + 1, by omega⟩) = 0 ∧
      ρ14 (u14 ⟨k + 1, by omega⟩) (u14 ⟨k, by omega⟩) = 0 := by
    intro k hk
    have hne_j : (⟨k, by omega⟩ : Fin 7) ≠ ⟨k + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    have hξ1 : ξ14Mat (u14 ⟨k, by omega⟩) (u14 ⟨k + 1, by omega⟩) = 0 :=
      hξ_zero_of_not (fun h => (swapDegEquiv_u14_ne_u14_succ hk).1 h.2)
    have hξ2 : ξ14Mat (u14 ⟨k + 1, by omega⟩) (u14 ⟨k, by omega⟩) = 0 :=
      hξ_zero_of_not (fun h => (swapDegEquiv_u14_ne_u14_succ hk).2 h.2)
    constructor
    · rw [ρ14, Matrix.add_apply, hξ1, add_zero]
      dsimp only [u14, equiv14]
      rw [matTensor_apply]
      simp only [Equiv.symm_apply_apply, expA7, Matrix.diagonal_apply_ne _ hne_j, zero_mul]
    · rw [ρ14, Matrix.add_apply, hξ2, add_zero]
      dsimp only [u14, equiv14]
      rw [matTensor_apply]
      simp only [Equiv.symm_apply_apply, expA7, Matrix.diagonal_apply_ne _ hne_j.symm, zero_mul]
  have hρ_vu_xi : ∀ (k : ℕ) (hk : k < 6),
      ρ14 (v14 ⟨k, by omega⟩) (u14 ⟨k + 1, by omega⟩) = ((ξ14 : ℝ) : ℂ) := by
    intro k hk
    have hne_j : (⟨k, by omega⟩ : Fin 7) ≠ ⟨k + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    have hlt := swapDegEquiv_v14_lt6 hk
    have hsw : v14 ⟨k, by omega⟩ ≠ u14 ⟨k + 1, by omega⟩ ∧
        swapDegEquiv (v14 ⟨k, by omega⟩) = u14 ⟨k + 1, by omega⟩ := ⟨hlt.2.2.2.2, hlt.1⟩
    simp only [ρ14, Matrix.add_apply, ξ14Mat, Matrix.of_apply, ite_true14 hsw]
    have h0 : (expA7 1 ⊗ₘ expZ2 1) (v14 ⟨k, by omega⟩) (u14 ⟨k + 1, by omega⟩) = 0 := by
      dsimp only [v14, u14, equiv14]
      rw [matTensor_apply]
      simp only [Equiv.symm_apply_apply, expA7, Matrix.diagonal_apply_ne _ hne_j, zero_mul]
    rw [h0, zero_add]
  have hchain : ∀ (k : ℕ) (hk : k < 7),
      A (u14 ⟨k, hk⟩) (u14 ⟨k, hk⟩) = α ∧
      (swapDegEquiv (u14 ⟨k, hk⟩) ≠ u14 ⟨k, hk⟩ →
        A (u14 ⟨k, hk⟩) (swapDegEquiv (u14 ⟨k, hk⟩)) = 0 ∧
        A (swapDegEquiv (u14 ⟨k, hk⟩)) (u14 ⟨k, hk⟩) = 0) ∧
      A (v14 ⟨k, hk⟩) (v14 ⟨k, hk⟩) = α ∧
      (swapDegEquiv (v14 ⟨k, hk⟩) ≠ v14 ⟨k, hk⟩ →
        A (v14 ⟨k, hk⟩) (swapDegEquiv (v14 ⟨k, hk⟩)) = 0 ∧
        A (swapDegEquiv (v14 ⟨k, hk⟩)) (v14 ⟨k, hk⟩) = 0) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hlt0 := swapDegEquiv_v14_lt6 (k := 0) (by norm_num : 0 < 6)
        have h0eq : (⟨0, hk⟩ : Fin 7) = 0 := rfl
        have hu0_fix : swapDegEquiv (u14 ⟨0, hk⟩) = u14 ⟨0, hk⟩ := by
          rw [h0eq]; exact swapDegEquiv_u14_zero
        have hv0_sw : swapDegEquiv (v14 ⟨0, hk⟩) = u14 ⟨1, by norm_num⟩ := by
          simpa using hlt0.1
        have hu1_sw : swapDegEquiv (u14 ⟨1, by norm_num⟩) = v14 ⟨0, hk⟩ := by
          simpa using hlt0.2.1
        have hv0_ne : swapDegEquiv (v14 ⟨0, hk⟩) ≠ v14 ⟨0, hk⟩ := by
          simpa using hlt0.2.2.1
        have hu1_ne : swapDegEquiv (u14 ⟨1, by norm_num⟩) ≠ u14 ⟨1, by norm_num⟩ := by
          simpa using hlt0.2.2.2.1
        have h_u1_v0 : A (u14 ⟨1, by norm_num⟩) (v14 ⟨0, hk⟩) = 0 := by
          have heq := congrFun (congrFun hAρ (u14 ⟨1, by norm_num⟩)) (u14 ⟨0, hk⟩)
          rw [hmul_L, hmul_R, ite_false14 hu1_ne, ite_true14 hu0_fix, hu1_sw] at heq
          rw [(hρ_uu_zero 0 (by norm_num)).2, mul_zero, zero_mul, zero_add,
            (hρ_uv ⟨0, hk⟩).2] at heq
          exact (mul_eq_zero.mp heq).resolve_right (hρ_uv_ne ⟨0, hk⟩)
        have h_v0_u1 : A (v14 ⟨0, hk⟩) (u14 ⟨1, by norm_num⟩) = 0 := by
          have heq := congrFun (congrFun hAρ (u14 ⟨0, hk⟩)) (u14 ⟨1, by norm_num⟩)
          rw [hmul_L, hmul_R, ite_true14 hu0_fix, ite_false14 hu1_ne, hu1_sw] at heq
          rw [(hρ_uu_zero 0 (by norm_num)).1, mul_zero, zero_mul, zero_add,
            (hρ_uv ⟨0, hk⟩).1] at heq
          exact (mul_eq_zero.mp heq.symm).resolve_left (hρ_uv_ne ⟨0, hk⟩)
        have h_v0_diag : A (v14 ⟨0, hk⟩) (v14 ⟨0, hk⟩) = α := by
          have heq := congrFun (congrFun hAρ (u14 ⟨0, hk⟩)) (v14 ⟨0, hk⟩)
          rw [hmul_L, hmul_R, ite_true14 hu0_fix, ite_false14 hv0_ne, hv0_sw] at heq
          rw [h_u1_v0, mul_zero, add_zero, (hρ_uv ⟨0, hk⟩).1] at heq
          have ha_eq : A (u14 ⟨0, hk⟩) (u14 ⟨0, hk⟩) = α := rfl
          rw [ha_eq] at heq
          exact mul_left_cancel₀ (hρ_uv_ne ⟨0, hk⟩) (by linear_combination heq.symm)
        exact ⟨rfl, fun h => False.elim (h hu0_fix), h_v0_diag,
          fun _ => by rw [hv0_sw]; exact ⟨h_v0_u1, h_u1_v0⟩⟩
    | succ k ih =>
        intro hk
        have hk_prev : k < 7 := by omega
        have hk6 : k < 6 := by omega
        obtain ⟨_, _, hv_prev, hv_off_prev⟩ := ih hk_prev
        have hltk := swapDegEquiv_v14_lt6 hk6
        have hsw_uk1 : swapDegEquiv (u14 ⟨k + 1, hk⟩) = v14 ⟨k, hk_prev⟩ := hltk.2.1
        have hsw_vk : swapDegEquiv (v14 ⟨k, hk_prev⟩) = u14 ⟨k + 1, hk⟩ := hltk.1
        have hv_ne_prev : swapDegEquiv (v14 ⟨k, hk_prev⟩) ≠ v14 ⟨k, hk_prev⟩ := hltk.2.2.1
        have hu1_ne : swapDegEquiv (u14 ⟨k + 1, hk⟩) ≠ u14 ⟨k + 1, hk⟩ := hltk.2.2.2.1
        obtain ⟨h_vk_uk1, h_uk1_vk⟩ := hv_off_prev hv_ne_prev
        rw [hsw_vk] at h_vk_uk1 h_uk1_vk
        have hu_curr : A (u14 ⟨k + 1, hk⟩) (u14 ⟨k + 1, hk⟩) = α := by
          have heq := congrFun (congrFun hAρ (v14 ⟨k, hk_prev⟩)) (u14 ⟨k + 1, hk⟩)
          rw [hmul_L, hmul_R, ite_false14 hv_ne_prev, ite_false14 hu1_ne, hsw_vk, hsw_uk1] at heq
          rw [h_vk_uk1, zero_mul, add_zero, mul_zero, add_zero, hv_prev, hρ_vu_xi k hk6] at heq
          have hξ_ne : ((ξ14 : ℝ) : ℂ) ≠ 0 := by unfold ξ14; norm_num
          exact mul_left_cancel₀ hξ_ne (by linear_combination heq.symm)
        by_cases hk1_6 : k + 1 = 6
        · have hv6_fix : swapDegEquiv (v14 ⟨k + 1, hk⟩) = v14 ⟨k + 1, hk⟩ := by
            have : (⟨k + 1, hk⟩ : Fin 7) = 6 := Fin.ext hk1_6
            rw [this]; exact swapDegEquiv_v14_six
          have hv_curr : A (v14 ⟨k + 1, hk⟩) (v14 ⟨k + 1, hk⟩) = α := by
            have heq := congrFun (congrFun hAρ (u14 ⟨k + 1, hk⟩)) (v14 ⟨k + 1, hk⟩)
            rw [hmul_L, hmul_R, ite_false14 hu1_ne, ite_true14 hv6_fix, hsw_uk1] at heq
            rw [h_uk1_vk, zero_mul, add_zero, hu_curr, (hρ_uv ⟨k + 1, hk⟩).1] at heq
            exact mul_left_cancel₀ (hρ_uv_ne ⟨k + 1, hk⟩) (by linear_combination heq.symm)
          exact ⟨hu_curr, fun _ => by rw [hsw_uk1]; exact ⟨h_uk1_vk, h_vk_uk1⟩,
            hv_curr, fun h => False.elim (h hv6_fix)⟩
        · have hk1_lt6 : k + 1 < 6 := by omega
          have hk2_lt7 : k + 2 < 7 := by omega
          have hltk1 := swapDegEquiv_v14_lt6 hk1_lt6
          have hsw_vk1 : swapDegEquiv (v14 ⟨k + 1, hk⟩) = u14 ⟨k + 2, hk2_lt7⟩ := hltk1.1
          have hsw_uk2 : swapDegEquiv (u14 ⟨k + 2, hk2_lt7⟩) = v14 ⟨k + 1, hk⟩ := hltk1.2.1
          have hv1_ne : swapDegEquiv (v14 ⟨k + 1, hk⟩) ≠ v14 ⟨k + 1, hk⟩ := hltk1.2.2.1
          have hu2_ne : swapDegEquiv (u14 ⟨k + 2, hk2_lt7⟩) ≠ u14 ⟨k + 2, hk2_lt7⟩ := hltk1.2.2.2.1
          have h_uk2_vk1 : A (u14 ⟨k + 2, hk2_lt7⟩) (v14 ⟨k + 1, hk⟩) = 0 := by
            have heq := congrFun (congrFun hAρ (u14 ⟨k + 2, hk2_lt7⟩)) (u14 ⟨k + 1, hk⟩)
            rw [hmul_L, hmul_R, ite_false14 hu2_ne, ite_false14 hu1_ne, hsw_uk2, hsw_uk1] at heq
            simp only [(hρ_uu_zero (k + 1) hk1_lt6).2, h_vk_uk1, (hρ_uv ⟨k + 1, hk⟩).2,
              mul_zero, zero_mul, add_zero, zero_add] at heq
            exact (mul_eq_zero.mp heq).resolve_right (hρ_uv_ne ⟨k + 1, hk⟩)
          have h_vk1_uk2 : A (v14 ⟨k + 1, hk⟩) (u14 ⟨k + 2, hk2_lt7⟩) = 0 := by
            have heq := congrFun (congrFun hAρ (u14 ⟨k + 1, hk⟩)) (u14 ⟨k + 2, hk2_lt7⟩)
            rw [hmul_L, hmul_R, ite_false14 hu1_ne, ite_false14 hu2_ne, hsw_uk1, hsw_uk2] at heq
            simp only [(hρ_uu_zero (k + 1) hk1_lt6).1, h_uk1_vk, (hρ_uv ⟨k + 1, hk⟩).1,
              mul_zero, zero_mul, add_zero, zero_add] at heq
            exact (mul_eq_zero.mp heq.symm).resolve_left (hρ_uv_ne ⟨k + 1, hk⟩)
          have hv_curr : A (v14 ⟨k + 1, hk⟩) (v14 ⟨k + 1, hk⟩) = α := by
            have heq := congrFun (congrFun hAρ (u14 ⟨k + 1, hk⟩)) (v14 ⟨k + 1, hk⟩)
            rw [hmul_L, hmul_R, ite_false14 hu1_ne, ite_false14 hv1_ne, hsw_uk1, hsw_vk1] at heq
            rw [h_uk1_vk, h_uk2_vk1, zero_mul, mul_zero, add_zero, add_zero, hu_curr,
              (hρ_uv ⟨k + 1, hk⟩).1] at heq
            exact mul_left_cancel₀ (hρ_uv_ne ⟨k + 1, hk⟩) (by linear_combination heq.symm)
          exact ⟨hu_curr, fun _ => by rw [hsw_uk1]; exact ⟨h_uk1_vk, h_vk_uk1⟩,
            hv_curr, fun _ => by rw [hsw_vk1]; exact ⟨h_vk1_uk2, h_uk2_vk1⟩⟩
  refine ⟨α, ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
    fin_cases b
    · exact (hchain j.val j.isLt).1
    · exact (hchain j.val j.isLt).2.2.1
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hpq, smul_zero]
    by_cases hdeg : degSum14 p = degSum14 q
    · rcases (degSum14_eq_iff p q).mp hdeg.symm with rfl | hq
      · exact False.elim (hpq rfl)
      · rw [hq]
        have hsw_ne : swapDegEquiv p ≠ p := fun h => hpq (hq.trans h).symm
        obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
        fin_cases b
        · exact ((hchain j.val j.isLt).2.1 hsw_ne).1
        · exact ((hchain j.val j.isLt).2.2.2 hsw_ne).1
    · exact zero_of_commute_M14_ne_degSum hAM hdeg

/-- **fourteen-dimensional example Theorem 1b (`Y14` Irreducibility)**:
    `Y14` is irreducible: any `14 × 14` matrix commuting with both `Y14 0` and `Y14 1` is scalar! -/
theorem isIrreducible_Y14 : IsIrreducibleExperiment Y14 := by
  intro A hA
  have hAM : A * M14 = M14 * A :=
    commute_riccati_of_commute_pair (isFaithful_Y14 0).1.1 (isFaithful_Y14 1).1 isPD_M14
      M14_riccati_Y14 A (hA 0) (hA 1)
  have hAT : A * Y14 1 = Y14 1 * A := hA 1
  have hY1_deg_off : ∀ p : Fin 14, swapDegEquiv p ≠ p → Y14 1 p (swapDegEquiv p) = 0 := by
    intro p hne
    rw [Y14_apply_eq 1]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, CPTPMap.ofEquiv_apply,
      swapDegEquiv_symm, Matrix.of_apply, swapDegEquiv_involutive]
    have h1 : (equiv14.symm p).1 ≠ (equiv14.symm (swapDegEquiv p)).1 :=
      swapDegEquiv_block_ne (Ne.symm hne) rfl
    have hD1 : ((expB7 ⊗ₑ expZ2) 1) p (swapDegEquiv p) = 0 := by
      dsimp only [expTensor, expB7]
      rw [matTensor_apply]
      change (Matrix.diagonal fun j => ((tildeB.coeff j.val : ℝ) : ℂ))
          (equiv14.symm p).1 (equiv14.symm (swapDegEquiv p)).1 * _ = 0
      rw [Matrix.diagonal_apply_ne _ h1, zero_mul]
    have hD2 : ((expB7 ⊗ₑ expZ2) 1) (swapDegEquiv p) p = 0 := by
      dsimp only [expTensor, expB7]
      rw [matTensor_apply]
      change (Matrix.diagonal fun j => ((tildeB.coeff j.val : ℝ) : ℂ))
          (equiv14.symm (swapDegEquiv p)).1 (equiv14.symm p).1 * _ = 0
      rw [Matrix.diagonal_apply_ne _ h1.symm, zero_mul]
    rw [hD1, hD2]; ring
  have hY1_deg_diag_ne : ∀ (k : ℕ) (hk : k < 6),
      Y14 1 (v14 ⟨k, by omega⟩) (v14 ⟨k, by omega⟩) ≠
      Y14 1 (u14 ⟨k + 1, by omega⟩) (u14 ⟨k + 1, by omega⟩) := by
    intro k hk
    have hltk := swapDegEquiv_v14_lt6 hk
    rw [Y14_apply_eq 1]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, CPTPMap.ofEquiv_apply,
      swapDegEquiv_symm, Matrix.of_apply, hltk.1, hltk.2.1, expTensor]
    dsimp only [v14, u14, equiv14]
    rw [matTensor_apply, matTensor_apply]
    simp only [Equiv.symm_apply_apply, expB7, diagonal_apply_eq, tildeB_coeff_eq, expZ2,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    intro heq
    have hre := congrArg Complex.re heq
    interval_cases k <;> norm_num [bVec7] at hre
  have hA_diag : ∀ p q : Fin 14, p ≠ q → A p q = 0 := by
    intro p q hpq
    by_cases hdeg : degSum14 p = degSum14 q
    · rcases (degSum14_eq_iff p q).mp hdeg.symm with rfl | hq
      · exact False.elim (hpq rfl)
      · subst hq
        have hsw_ne : swapDegEquiv p ≠ p := Ne.symm hpq
        have heq := congrFun (congrFun hAT p) (swapDegEquiv p)
        have hL : (A * Y14 1) p (swapDegEquiv p) =
            A p (swapDegEquiv p) * Y14 1 (swapDegEquiv p) (swapDegEquiv p) := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            hY1_deg_off p hsw_ne, mul_zero, zero_add]
          rw [Finset.sum_eq_single (swapDegEquiv p)]
          · intro r hr hr_sw
            have hrp : r ≠ p := Finset.ne_of_mem_erase hr
            have hd_ne : degSum14 p ≠ degSum14 r := by
              intro hd
              rcases (degSum14_eq_iff p r).mp hd.symm with h1 | h2
              · exact hrp h1
              · exact hr_sw h2
            rw [zero_of_commute_M14_ne_degSum hAM hd_ne, zero_mul]
          · intro hnot
            exact False.elim (hnot (Finset.mem_erase.mpr ⟨hsw_ne, Finset.mem_univ _⟩))
        have hR : (Y14 1 * A) p (swapDegEquiv p) =
            Y14 1 p p * A p (swapDegEquiv p) := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          have hrest : ∑ r ∈ Finset.univ.erase p, Y14 1 p r * A r (swapDegEquiv p) = 0 := by
            rw [Finset.sum_eq_single (swapDegEquiv p)]
            · rw [hY1_deg_off p hsw_ne, zero_mul]
            · intro r hr hr_sw
              have hrp : r ≠ p := Finset.ne_of_mem_erase hr
              have hd_ne : degSum14 r ≠ degSum14 (swapDegEquiv p) := by
                rw [degSum14_swapDegEquiv]
                intro hd
                rcases (degSum14_eq_iff p r).mp hd with h1 | h2
                · exact hrp h1
                · exact hr_sw h2
              rw [zero_of_commute_M14_ne_degSum hAM hd_ne, mul_zero]
            · intro hnot
              exact False.elim (hnot (Finset.mem_erase.mpr ⟨hsw_ne, Finset.mem_univ _⟩))
          rw [hrest, add_zero]
        rw [hL, hR] at heq
        have hdiff : (Y14 1 (swapDegEquiv p) (swapDegEquiv p) - Y14 1 p p) * A p (swapDegEquiv p) = 0 := by
          linear_combination heq
        have hne_diag : Y14 1 (swapDegEquiv p) (swapDegEquiv p) - Y14 1 p p ≠ 0 := by
          intro h0
          have heq_d : Y14 1 p p = Y14 1 (swapDegEquiv p) (swapDegEquiv p) := (sub_eq_zero.mp h0).symm
          obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
          fin_cases j <;> fin_cases b
          · exact hsw_ne rfl
          · exact hY1_deg_diag_ne 0 (by norm_num) heq_d
          · exact hY1_deg_diag_ne 0 (by norm_num) heq_d.symm
          · exact hY1_deg_diag_ne 1 (by norm_num) heq_d
          · exact hY1_deg_diag_ne 1 (by norm_num) heq_d.symm
          · exact hY1_deg_diag_ne 2 (by norm_num) heq_d
          · exact hY1_deg_diag_ne 2 (by norm_num) heq_d.symm
          · exact hY1_deg_diag_ne 3 (by norm_num) heq_d
          · exact hY1_deg_diag_ne 3 (by norm_num) heq_d.symm
          · exact hY1_deg_diag_ne 4 (by norm_num) heq_d
          · exact hY1_deg_diag_ne 4 (by norm_num) heq_d.symm
          · exact hY1_deg_diag_ne 5 (by norm_num) heq_d
          · exact hY1_deg_diag_ne 5 (by norm_num) heq_d.symm
          · exact hsw_ne rfl
        exact (mul_eq_zero.mp hdiff).resolve_left hne_diag
    · exact zero_of_commute_M14_ne_degSum hAM hdeg
  have hedge_eq : ∀ p q : Fin 14, Y14 1 p q ≠ 0 → A p p = A q q := by
    intro p q hpq
    have heq := congrFun (congrFun hAT p) q
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single p (fun r _ hrp => by rw [hA_diag p r hrp.symm, zero_mul])
        (fun hm => False.elim (hm (Finset.mem_univ _))),
      Finset.sum_eq_single q (fun r _ hrq => by rw [hA_diag r q hrq, mul_zero])
        (fun hm => False.elim (hm (Finset.mem_univ _)))] at heq
    have hsub : (A p p - A q q) * Y14 1 p q = 0 := by linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hpq)
  have hD_re_nn : ∀ r c : Fin 14, 0 ≤ (((expB7 ⊗ₑ expZ2) 1) r c).re := by
    intro r c
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := equiv14.surjective r
    obtain ⟨⟨j₂, b₂⟩, rfl⟩ := equiv14.surjective c
    dsimp only [equiv14, expTensor]
    rw [matTensor_apply]
    simp only [Equiv.symm_apply_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [expB7, diagonal_apply_eq, tildeB_coeff_eq]
      have hb_nn : 0 ≤ bVec7 j₁ := le_of_lt (bVec7_pos j₁)
      fin_cases b₁ <;> fin_cases b₂ <;> simp [expZ2] <;> positivity
    · simp [expB7, Matrix.diagonal_apply_ne _ hj]
  have hY1_pos_of_D : ∀ p q : Fin 14,
      0 < (((expB7 ⊗ₑ expZ2) 1) p q).re ∨
        0 < (((expB7 ⊗ₑ expZ2) 1) (swapDegEquiv p) (swapDegEquiv q)).re →
      Y14 1 p q ≠ 0 := by
    intro p q hpos h0
    have hre := congrArg Complex.re (Y14_apply_eq 1 ▸ h0)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, CPTPMap.ofEquiv_apply,
      swapDegEquiv_symm, Matrix.of_apply, Complex.add_re, Complex.zero_re] at hre
    have hc1 : ((2 / 3 : ℂ) * ((expB7 ⊗ₑ expZ2) 1) p q).re =
        (2 / 3 : ℝ) * (((expB7 ⊗ₑ expZ2) 1) p q).re := by
      have : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; norm_num
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hc2 : ((1 / 3 : ℂ) * ((expB7 ⊗ₑ expZ2) 1) (swapDegEquiv p) (swapDegEquiv q)).re =
        (1 / 3 : ℝ) * (((expB7 ⊗ₑ expZ2) 1) (swapDegEquiv p) (swapDegEquiv q)).re := by
      have : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; norm_num
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hc1, hc2] at hre
    have hn1 := hD_re_nn p q
    have hn2 := hD_re_nn (swapDegEquiv p) (swapDegEquiv q)
    rcases hpos with h1 | h2 <;> linarith
  have hD_uv_pos : ∀ j : Fin 7, 0 < (((expB7 ⊗ₑ expZ2) 1) (u14 j) (v14 j)).re := by
    intro j
    simp only [expTensor, u14, v14, equiv14, matTensor_apply, Equiv.symm_apply_apply, expB7,
      diagonal_apply_eq, tildeB_coeff_eq, expZ2, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    have hc : ((bVec7 j : ℝ) : ℂ) * (1 / 10 : ℂ) = ((bVec7 j / 10 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_re]
    exact div_pos (bVec7_pos j) (by norm_num)
  have huv_eq : ∀ j : Fin 7, A (v14 j) (v14 j) = A (u14 j) (u14 j) := fun j =>
    (hedge_eq (u14 j) (v14 j) (hY1_pos_of_D _ _ (Or.inl (hD_uv_pos j)))).symm
  have hu01 : A (u14 1) (u14 1) = A (u14 0) (u14 0) := by
    refine (hedge_eq (u14 0) (u14 1) (hY1_pos_of_D _ _ (Or.inr ?_))).symm
    have hs0 : swapDegEquiv (u14 0) = u14 0 := by decide
    have hs1 : swapDegEquiv (u14 1) = v14 0 := by decide
    rw [hs0, hs1]; exact hD_uv_pos 0
  have hstep_jump : ∀ (k : ℕ) (hk : 1 ≤ k) (hk5 : k ≤ 5),
      A (u14 ⟨k + 1, by omega⟩) (u14 ⟨k + 1, by omega⟩) =
      A (u14 ⟨k - 1, by omega⟩) (u14 ⟨k - 1, by omega⟩) := by
    intro k hk hk5
    have h1 : A (u14 ⟨k + 1, by omega⟩) (u14 ⟨k + 1, by omega⟩) =
        A (v14 ⟨k - 1, by omega⟩) (v14 ⟨k - 1, by omega⟩) := by
      refine (hedge_eq (v14 ⟨k - 1, by omega⟩) (u14 ⟨k + 1, by omega⟩)
        (hY1_pos_of_D _ _ (Or.inr ?_))).symm
      have hsv : swapDegEquiv (v14 ⟨k - 1, by omega⟩) = u14 ⟨k, by omega⟩ := by
        have hlt := (swapDegEquiv_v14_lt6 (k := k - 1) (by omega)).1
        have hfin : (⟨k - 1 + 1, by omega⟩ : Fin 7) = ⟨k, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rwa [hfin] at hlt
      have hsu : swapDegEquiv (u14 ⟨k + 1, by omega⟩) = v14 ⟨k, by omega⟩ :=
        (swapDegEquiv_v14_lt6 (k := k) (by omega)).2.1
      rw [hsv, hsu]; exact hD_uv_pos ⟨k, by omega⟩
    rw [h1, huv_eq ⟨k - 1, by omega⟩]
  have hu2 : A (u14 2) (u14 2) = A (u14 0) (u14 0) := hstep_jump 1 le_rfl (by omega)
  have hu3 : A (u14 3) (u14 3) = A (u14 0) (u14 0) := (hstep_jump 2 (by omega) (by omega)).trans hu01
  have hu4 : A (u14 4) (u14 4) = A (u14 0) (u14 0) := (hstep_jump 3 (by omega) (by omega)).trans hu2
  have hu5 : A (u14 5) (u14 5) = A (u14 0) (u14 0) := (hstep_jump 4 (by omega) (by omega)).trans hu3
  have hu6 : A (u14 6) (u14 6) = A (u14 0) (u14 0) := (hstep_jump 5 (by omega) le_rfl).trans hu4
  refine ⟨A (u14 0) (u14 0), ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    obtain ⟨⟨j, b⟩, rfl⟩ := equiv14.surjective p
    fin_cases b
    · change A (u14 j) (u14 j) = A (u14 0) (u14 0)
      fin_cases j
      · rfl
      · exact hu01
      · exact hu2
      · exact hu3
      · exact hu4
      · exact hu5
      · exact hu6
    · change A (v14 j) (v14 j) = A (u14 0) (u14 0)
      rw [huv_eq j]
      fin_cases j
      · rfl
      · exact hu01
      · exact hu2
      · exact hu3
      · exact hu4
      · exact hu5
      · exact hu6
  · rw [hA_diag p q hpq, Matrix.smul_apply, Matrix.one_apply_ne hpq, smul_zero]

/-- Both `X14` and `Y14` are genuinely quantum (noncommuting) experiments. -/
theorem noncommuting_X14_and_Y14 :
    (X14 0 * X14 1 ≠ X14 1 * X14 0) ∧ (Y14 0 * Y14 1 ≠ Y14 1 * Y14 0) := by
  constructor
  · intro hcomm
    obtain ⟨α, hα⟩ := isIrreducible_X14 (X14 0) (fun i => by fin_cases i <;> [rfl; exact hcomm])
    have h01 := congrFun (congrFun hα (u14 0)) (v14 0)
    have hne : u14 0 ≠ v14 0 := by decide
    simp only [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] at h01
    have hX0_uv : X14 0 (u14 0) (v14 0) ≠ 0 := by
      dsimp only [X14, Fin.isValue, Matrix.cons_val_zero]
      rw [M14_eq_diagonal]
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hm0 : ((m14Real (u14 0) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (by unfold m14Real; positivity)
      have hm1 : ((m14Real (v14 0) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (by unfold m14Real; positivity)
      have hnot0 : ¬ (u14 0 ≠ v14 0 ∧ swapDegEquiv (u14 0) = v14 0) :=
        fun h => (swapDegEquiv_u14_ne_v14 0).1 h.2
      have hξ0 : ξ14Mat (u14 0) (v14 0) = 0 := by
        simp only [ξ14Mat, Matrix.of_apply, ite_false14 hnot0]
      have hρ : ρ14 (u14 0) (v14 0) ≠ 0 := by
        rw [ρ14, Matrix.add_apply, hξ0, add_zero]
        dsimp only [u14, v14, equiv14]
        rw [matTensor_apply]
        simp only [Equiv.symm_apply_apply, expA7, diagonal_apply_eq, tildeA_coeff_eq, expZ2,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        norm_num [aVec]
      exact mul_ne_zero (mul_ne_zero hm0 hρ) hm1
    exact hX0_uv h01
  · intro hcomm
    obtain ⟨α, hα⟩ := isIrreducible_Y14 (Y14 1) (fun i => by fin_cases i <;> [exact hcomm.symm; rfl])
    have h01 := congrFun (congrFun hα (u14 0)) (v14 0)
    have hne : u14 0 ≠ v14 0 := by decide
    simp only [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] at h01
    have hY1_uv : Y14 1 (u14 0) (v14 0) ≠ 0 := by
      rw [Y14_apply_eq 1]
      have hs0 : swapDegEquiv (u14 0) = u14 0 := swapDegEquiv_u14_zero
      have hs1 : swapDegEquiv (v14 0) = u14 1 := (swapDegEquiv_v14_lt6 (k := 0) (by norm_num)).1
      have hne01 : (0 : Fin 7) ≠ 1 := by decide
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, CPTPMap.ofEquiv_apply,
        swapDegEquiv_symm, Matrix.of_apply, hs0, hs1, expTensor]
      dsimp only [u14, v14, equiv14]
      rw [matTensor_apply, matTensor_apply]
      simp only [Equiv.symm_apply_apply, expB7, diagonal_apply_eq, Matrix.diagonal_apply_ne _ hne01,
        tildeB_coeff_eq, expZ2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [bVec7]
    exact hY1_uv h01

/-! ## 5. All-Block Convertibility `X14^{⊗ n} → Y14^{⊗ (n - 1)}` (`∀ n ≥ 1`) -/

/-- General tensor-power split `(E₁ ⊗ₑ E₂)^{⊗ k} → E₁^{⊗ k} ⊗ₑ E₂^{⊗ k}`. -/
lemma exactConvertible_tensorPow_split {h d₁ d₂ : ℕ}
    (E₁ : Experiment h d₁) (E₂ : Experiment h d₂) :
    ∀ k : ℕ, ExactConvertible (expTensorPow (E₁ ⊗ₑ E₂) k) (expTensorPow E₁ k ⊗ₑ expTensorPow E₂ k)
  | 0 => by
      refine ⟨CPTPMap.id 1, fun _ => ?_⟩
      change (CPTPMap.id 1).apply (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)
      rw [CPTPMap.id_apply, matTensor_one]
  | k + 1 => by
      have s1 := (exactConvertible_tensorPow_split E₁ E₂ k).tensor (ExactConvertible.refl (E₁ ⊗ₑ E₂))
      have s2 := exactConvertible_assoc_right (expTensorPow E₁ k) (expTensorPow E₂ k) (E₁ ⊗ₑ E₂)
      have s3 := (ExactConvertible.refl (expTensorPow E₁ k)).tensor
        (exactConvertible_assoc_left (expTensorPow E₂ k) E₁ E₂)
      have s4 := (ExactConvertible.refl (expTensorPow E₁ k)).tensor
        ((exactConvertible_comm (expTensorPow E₂ k) E₁).tensor (ExactConvertible.refl E₂))
      have s5 := (ExactConvertible.refl (expTensorPow E₁ k)).tensor
        (exactConvertible_assoc_right E₁ (expTensorPow E₂ k) E₂)
      have s6 := exactConvertible_assoc_left (expTensorPow E₁ k) E₁ (expTensorPow E₂ k ⊗ₑ E₂)
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- General tensor-power join `E₁^{⊗ k} ⊗ₑ E₂^{⊗ k} → (E₁ ⊗ₑ E₂)^{⊗ k}`. -/
lemma exactConvertible_tensorPow_join {h d₁ d₂ : ℕ}
    (E₁ : Experiment h d₁) (E₂ : Experiment h d₂) :
    ∀ k : ℕ, ExactConvertible (expTensorPow E₁ k ⊗ₑ expTensorPow E₂ k) (expTensorPow (E₁ ⊗ₑ E₂) k)
  | 0 => by
      refine ⟨CPTPMap.id 1, fun _ => ?_⟩
      change (CPTPMap.id 1).apply ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ)
      rw [CPTPMap.id_apply, matTensor_one]
  | k + 1 => by
      have s1 := exactConvertible_assoc_right (expTensorPow E₁ k) E₁ (expTensorPow E₂ k ⊗ₑ E₂)
      have s2 := (ExactConvertible.refl (expTensorPow E₁ k)).tensor
        (exactConvertible_assoc_left E₁ (expTensorPow E₂ k) E₂)
      have s3 := (ExactConvertible.refl (expTensorPow E₁ k)).tensor
        ((exactConvertible_comm E₁ (expTensorPow E₂ k)).tensor (ExactConvertible.refl E₂))
      have s4 := (ExactConvertible.refl (expTensorPow E₁ k)).tensor
        (exactConvertible_assoc_right (expTensorPow E₂ k) E₁ E₂)
      have s5 := exactConvertible_assoc_left (expTensorPow E₁ k) (expTensorPow E₂ k) (E₁ ⊗ₑ E₂)
      have s6 := (exactConvertible_tensorPow_join E₁ E₂ k).tensor (ExactConvertible.refl (E₁ ⊗ₑ E₂))
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- 7-block decoherence channel `X14 → expA7 ⊗ₑ expZ2`. -/
lemma exactConvertible_X14_to_AZ : ExactConvertible X14 (expA7 ⊗ₑ expZ2) := by
  let grp14 : Fin 14 → Fin 7 := fun p => (equiv14.symm p).1
  refine ⟨groupDecohCPTP grp14, fun i => ?_⟩
  rw [groupDecohCPTP_apply]
  have hkill_ξ : ∀ p q : Fin 14, grp14 p = grp14 q → ξ14Mat p q = 0 := by
    intro p q hgrp
    simp only [ξ14Mat, Matrix.of_apply]
    have hnot : ¬ (p ≠ q ∧ swapDegEquiv p = q) := by
      rintro ⟨h1, h2⟩
      exact swapDegEquiv_block_ne h1 h2 hgrp
    exact ite_false14 hnot _ _
  have hkeep_AZ : ∀ (k : Fin 2) (p q : Fin 14),
      (if grp14 p = grp14 q then ((expA7 ⊗ₑ expZ2) k) p q else 0) = ((expA7 ⊗ₑ expZ2) k) p q := by
    intro k p q
    by_cases hg : grp14 p = grp14 q
    · exact ite_true14 hg _ _
    · rw [ite_false14 hg]
      dsimp only [grp14, equiv14] at hg
      simp only [expTensor, matTensor_apply]
      fin_cases k <;> simp [expA7, Matrix.diagonal_apply_ne _ hg]
  fin_cases i
  · change Matrix.of (fun r c => if grp14 r = grp14 c then X14 0 r c else 0) = (expA7 ⊗ₑ expZ2) 0
    ext p q
    have hexp : X14 0 = (expA7 ⊗ₑ expZ2) 0 + M14 * ξ14Mat * M14 := by
      change M14 * ρ14 * M14 = (expA7 0 ⊗ₘ expZ2 0) + M14 * ξ14Mat * M14
      unfold ρ14
      simp only [Matrix.mul_add, Matrix.add_mul]
      congr 1
      unfold M14
      rw [matTensor_mul, matTensor_mul, M7_riccati_A, MZ_riccati]
    rw [hexp]
    simp only [Matrix.of_apply, Matrix.add_apply]
    by_cases hg : grp14 p = grp14 q
    · rw [ite_true14 hg]
      have hMξ0 : (M14 * ξ14Mat * M14) p q = 0 := by
        rw [M14_eq_diagonal]
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hkill_ξ p q hg, mul_zero, zero_mul]
      rw [hMξ0, add_zero]
    · have h := hkeep_AZ 0 p q
      rw [ite_false14 hg] at h ⊢
      exact h
  · change Matrix.of (fun r c => if grp14 r = grp14 c then ρ14 r c else 0) = (expA7 ⊗ₑ expZ2) 1
    ext p q
    unfold ρ14
    simp only [Matrix.of_apply, Matrix.add_apply]
    by_cases hg : grp14 p = grp14 q
    · rw [ite_true14 hg, hkill_ξ p q hg, add_zero]; rfl
    · have h := hkeep_AZ 1 p q
      rw [ite_false14 hg] at h ⊢
      exact h

lemma exactConvertible_BZ_to_Y14 : ExactConvertible (expB7 ⊗ₑ expZ2) Y14 :=
  ⟨prepY14CPTP, fun _ => rfl⟩

/-- **fourteen-dimensional example All-Block Yield Achievability (`X14^{⊗ n} → Y14^{⊗ (n - 1)}`)**:
    For every block length `n ≥ 1`, there exists a single common physical `CPTPMap` converting
    `X14^{⊗ n}` into `Y14^{⊗ (n - 1)}`! -/
theorem exactConvertible_X14_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    ExactConvertible (expTensorPow X14 n) (expTensorPow Y14 (n - 1)) := by
  by_cases hn1 : n = 1
  · subst hn1
    exact exactConvertible_to_zero_pow (isValidExperiment_tensorPow isFaithful_X14.isValid 1) Y14
  · have hn2 : 2 ≤ n := by omega
    have s1 := exactConvertible_X14_to_AZ.tensorPow n
    have s2 := exactConvertible_tensorPow_split expA7 expZ2 n
    have s3 := (exactConvertible_expA7_pow_pred hn2).tensor
      (exactConvertible_tensorPow_le isFaithful_expZ2.isValid (by omega : n - 1 ≤ n))
    have s4 := exactConvertible_tensorPow_join expB7 expZ2 (n - 1)
    have s5 := exactConvertible_BZ_to_Y14.tensorPow (n - 1)
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-! ## 6. Moment Obstruction at `p = 3` & Universal Faithful Quantum Catalysis Impossibility -/

lemma trace_X14_M14_pow (p : ℕ) :
    Matrix.trace (X14 1 * (M14 ^ p)) =
      Matrix.trace (expA7 1 * (M7 ^ p)) * Matrix.trace (expZ2 1 * (MZ ^ p)) := by
  change Matrix.trace (ρ14 * (M14 ^ p)) =
    Matrix.trace (expA7 1 * (M7 ^ p)) * Matrix.trace (expZ2 1 * (MZ ^ p))
  unfold ρ14
  rw [Matrix.add_mul, Matrix.trace_add]
  have hξ_zero : Matrix.trace (ξ14Mat * (M14 ^ p)) = 0 := by
    have hdiag_pow : M14 ^ p = Matrix.diagonal (fun q : Fin 14 => (((m14Real q) ^ p : ℝ) : ℂ)) := by
      rw [M14_eq_diagonal]
      induction p with
      | zero =>
          ext r c; by_cases h : r = c <;> [subst h; skip]
          · simp
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      | succ k ih =>
          rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
          refine congrArg Matrix.diagonal (funext fun q => ?_)
          simp only [← Complex.ofReal_mul, ← pow_succ]
    rw [hdiag_pow]
    simp [Matrix.trace, Matrix.mul_diagonal, ξ14Mat]
  rw [hξ_zero, add_zero]
  unfold M14
  rw [matTensor_pow, matTensor_mul, matTensor_trace]

lemma trace_Y14_M14_pow (p : ℕ) :
    Matrix.trace (Y14 1 * (M14 ^ p)) =
      Matrix.trace (expB7 1 * (M7 ^ p)) * Matrix.trace (expZ2 1 * (MZ ^ p)) := by
  rw [Y14_apply_eq 1, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  have hdiag_pow : M14 ^ p = Matrix.diagonal (fun q : Fin 14 => (((m14Real q) ^ p : ℝ) : ℂ)) := by
    rw [M14_eq_diagonal]
    induction p with
    | zero =>
        ext r c; by_cases h : r = c <;> [subst h; skip]
        · simp
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    | succ k ih =>
        rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
        refine congrArg Matrix.diagonal (funext fun q => ?_)
        simp only [← Complex.ofReal_mul, ← pow_succ]
  have hsw_tr : Matrix.trace (((CPTPMap.ofEquiv swapDegEquiv).apply ((expB7 ⊗ₑ expZ2) 1)) * (M14 ^ p)) =
      Matrix.trace (((expB7 ⊗ₑ expZ2) 1) * (M14 ^ p)) := by
    rw [hdiag_pow]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, CPTPMap.ofEquiv_apply,
      swapDegEquiv_symm, Matrix.of_apply]
    rw [← swapDegEquiv.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [swapDegEquiv_involutive, m14Real_swapDegEquiv]
  rw [hsw_tr]
  have hcomb : (2 / 3 : ℂ) • Matrix.trace (((expB7 ⊗ₑ expZ2) 1) * (M14 ^ p)) +
      (1 / 3 : ℂ) • Matrix.trace (((expB7 ⊗ₑ expZ2) 1) * (M14 ^ p)) =
      Matrix.trace (((expB7 ⊗ₑ expZ2) 1) * (M14 ^ p)) := by
    simp only [smul_eq_mul]; ring
  rw [hcomb]
  unfold M14 expTensor
  rw [matTensor_pow, matTensor_mul, matTensor_trace]

lemma rootFidelity_X14_eq_Y14 :
    (Matrix.trace (X14 1 * M14)).re = (Matrix.trace (Y14 1 * M14)).re := by
  have hX := trace_X14_M14_pow 1
  have hY := trace_Y14_M14_pow 1
  simp only [pow_one] at hX hY
  have hAB : Matrix.trace (expA7 1 * M7) = Matrix.trace (expB7 1 * M7) := by
    dsimp only [expA7, expB7, M7, m7Real]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, diagonal_apply_eq,
      tildeA_coeff_eq, tildeB_coeff_eq, Fin.sum_univ_seven]
    norm_num [aVec, bVec7]
  rw [hX, hY, hAB]

lemma third_moment_X14_ne_Y14 :
    (Matrix.trace (X14 1 * (M14 ^ 3))).re ≠ (Matrix.trace (Y14 1 * (M14 ^ 3))).re := by
  rw [trace_X14_M14_pow 3, trace_Y14_M14_pow 3]
  have hZ := moment_re_pos_and_im_zero (by norm_num : 0 < 2) (isFaithful_expZ2 1).1 isPD_MZ 3
  have hZc : Matrix.trace (expZ2 1 * (MZ ^ 3)) =
      (((Matrix.trace (expZ2 1 * (MZ ^ 3))).re : ℝ) : ℂ) :=
    Complex.ext rfl hZ.2
  have hA3 : Matrix.trace (expA7 1 * (M7 ^ 3)) = ((15625 / 5832 : ℝ) : ℂ) := by
    dsimp only [expA7, M7, m7Real]
    have hM3 : (Matrix.diagonal fun j : Fin 7 => (((2 : ℝ) ^ j.val / 8 : ℝ) : ℂ)) ^ 3 =
        Matrix.diagonal fun j : Fin 7 => (((((2 : ℝ) ^ j.val / 8) ^ 3 : ℝ)) : ℂ) := by
      rw [pow_succ, pow_two, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun j => by push_cast; ring)
    rw [hM3, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, diagonal_apply_eq, tildeA_coeff_eq,
      Fin.sum_univ_seven]
    norm_num [aVec]
  have hB3 : Matrix.trace (expB7 1 * (M7 ^ 3)) = ((619897 / 233280 : ℝ) : ℂ) := by
    dsimp only [expB7, M7, m7Real]
    have hM3 : (Matrix.diagonal fun j : Fin 7 => (((2 : ℝ) ^ j.val / 8 : ℝ) : ℂ)) ^ 3 =
        Matrix.diagonal fun j : Fin 7 => (((((2 : ℝ) ^ j.val / 8) ^ 3 : ℝ)) : ℂ) := by
      rw [pow_succ, pow_two, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun j => by push_cast; ring)
    rw [hM3, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, diagonal_apply_eq, tildeB_coeff_eq,
      Fin.sum_univ_seven]
    norm_num [bVec7]
  rw [hA3, hB3, hZc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re]
  intro heq
  have hcancel : (15625 / 5832 : ℝ) = (619897 / 233280 : ℝ) :=
    mul_right_cancel₀ (ne_of_gt hZ.1) heq
  norm_num at hcancel

/-- **fourteen-dimensional example Universal Faithful Quantum Catalyst Impossibility Theorem**:
    For EVERY block length `n ≥ 1` and ANY finite-dimensional faithful quantum catalyst
    `K : Experiment 2 d_k` (`0 < d_k`, `IsFaithfulExperiment K`), exact catalytic conversion
    `(X14^{⊗ n} ⊗ₑ K) → (Y14^{⊗ n} ⊗ₑ K)` is strictly impossible! -/
theorem no_catalytic_with_any_faithful_X14_Y14 {n : ℕ} (hn : 1 ≤ n)
    {d_k : ℕ} (K : Experiment 2 d_k) (hdk : 0 < d_k) (hK : IsFaithfulExperiment K) :
    ¬ CatalyticConvertibleWith (expTensorPow X14 n) (expTensorPow Y14 n) K := by
  intro hconv
  have hmom3 := faithful_catalytic_moment_cancel
    (by norm_num : 0 < 14) (by norm_num : 0 < 14) hdk
    (isFaithful_X14 1).1 (isFaithful_Y14 1).1 isPD_M14 isPD_M14
    M14_riccati_X14 M14_riccati_Y14 rootFidelity_X14_eq_Y14 hK hn hconv 3
  exact third_moment_X14_ne_Y14 hmom3

/-- Existential packaging: `¬ FaithfulCatalyticConvertible (X14^{⊗ n}) (Y14^{⊗ n})` for all `n ≥ 1`! -/
theorem no_faithful_catalytic_X14_Y14 {n : ℕ} (hn : 1 ≤ n) :
    ¬ FaithfulCatalyticConvertible (expTensorPow X14 n) (expTensorPow Y14 n) := by
  rintro ⟨d_k, K, hdk, hK, hconv⟩
  exact no_catalytic_with_any_faithful_X14_Y14 hn K hdk hK hconv

/-- **Unassisted Equal-Length Impossibility (`X14^{⊗ n} ↛ Y14^{⊗ n}`)**:
    Immediate special case of `no_catalytic_with_any_faithful_X14_Y14` using the 1D trivial catalyst! -/
theorem no_unassisted_equal_block_X14_Y14 {n : ℕ} (hn : 1 ≤ n) :
    ¬ ExactConvertible (expTensorPow X14 n) (expTensorPow Y14 n) := by
  intro hconv
  let K_triv : Experiment 2 1 := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hK_triv : IsFaithfulExperiment K_triv := fun _ =>
    ⟨isPD_one 1, by simp [K_triv, Matrix.trace]⟩
  have hcat : CatalyticConvertibleWith (expTensorPow X14 n) (expTensorPow Y14 n) K_triv :=
    hconv.tensor (ExactConvertible.refl K_triv)
  exact no_catalytic_with_any_faithful_X14_Y14 hn K_triv Nat.zero_lt_one hK_triv hcat

/-- **fourteen-dimensional example Master Exact Yield Theorem**:
    For EVERY block length `n ≥ 1`, the exact optimal unassisted yield of `(X14, Y14)` is
    `M(X14, Y14; n) = n - 1`! -/
theorem exactMaxYield_X14_Y14 {n : ℕ} (hn : 1 ≤ n) :
    IsExactMaxYield X14 Y14 n (n - 1) :=
  isExactMaxYield_pred_of_no_equal_block isFaithful_Y14.isValid hn
    (exactConvertible_X14_pow_pred hn) (no_unassisted_equal_block_X14_Y14 hn)

end QuantumCritical
