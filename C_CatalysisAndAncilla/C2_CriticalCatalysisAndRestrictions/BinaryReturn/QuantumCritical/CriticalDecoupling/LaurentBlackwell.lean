module

public import QuantumCritical.CriticalDecoupling.FiveDimCatalytic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shifted Polynomial Positivity & Constructive Two-Row Blackwell CPTP Synthesis (`LaurentBlackwell.lean`)

This module formalizes §1 of fourteen-dimensional example completely constructively (without Hahn–Banach or Farkas
separation):
1. **Shifted Polynomial Factorization & Coefficient Positivity (`exists_nonneg_quotient_poly`)**:
   Setting `tildeU(z) = (z + 2)^2 / 9`, `Q(z) = (z - 1)(z - 4)`, `tildeH(z) = Q(z)(z - 2)^2`,
   `eps14 = 1/1000`, `tildeA = tildeU^3`, and `tildeB = tildeU(tildeU^2 - eps14 * tildeH)` in `ℝ[X]`,
   we prove that for every `n ≥ 2` there exists `R_n ∈ ℝ[X]` with nonnegative coefficients such that
   `tildeA^n - X^3 * tildeB^(n - 1) = Q * R_n`;
2. **Constructive Finite Two-Row Blackwell Coupling Theorem (`exists_two_row_coupling`)**:
   By strong induction on disjoint support cardinality, call-option dominance at grid nodes
   constructively yields an explicit nonnegative coupling matrix `C`, inducing a column-stochastic
   classical kernel and physical `CPTPMap`;
3. **All-Block Diagonal CPTP Conversion (`exactConvertible_expA7_pow_pred`)**:
   Combining sufficient-statistic grid compression `7^n → 6n + 1`, the Blackwell grid kernel,
   and conditional grid splitting `6n + 1 → 7^(n - 1)` via `measurePrepareDiagCPTP`, we construct
   a common physical `CPTPMap` realizing `expA7^{⊗ n} → expB7^{⊗ (n - 1)}` for every `n ≥ 2`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators Polynomial
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Coefficientwise Nonnegativity in `ℝ[X]` and Binomial Quadratic Bound -/

/-- Coefficientwise nonnegativity `P ≽ 0` in `ℝ[X]`. -/
def PolyNonneg (P : ℝ[X]) : Prop :=
  ∀ m : ℕ, 0 ≤ P.coeff m

/-- Coefficientwise partial order `P ≼ₚ Q` in `ℝ[X]`. -/
def PolyLE (P Q : ℝ[X]) : Prop :=
  PolyNonneg (Q - P)

private lemma ite_true {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

lemma coeff_mul_X_zero (P : ℝ[X]) : (P * X).coeff 0 = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have h2 : x.2 = 0 := by omega
  rw [h2, coeff_X_zero, mul_zero]

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

lemma polyNonneg_zero : PolyNonneg 0 := fun _ => by simp

lemma polyNonneg_C {c : ℝ} (hc : 0 ≤ c) : PolyNonneg (C c) := fun m => by
  rcases m with _ | m <;> simp [hc]

lemma polyNonneg_X : PolyNonneg X := fun m => by
  rw [coeff_X]; split_ifs <;> norm_num

lemma PolyNonneg.add {P Q : ℝ[X]} (hP : PolyNonneg P) (hQ : PolyNonneg Q) :
    PolyNonneg (P + Q) := fun m => by
  rw [coeff_add]; exact add_nonneg (hP m) (hQ m)

lemma PolyNonneg.mul {P Q : ℝ[X]} (hP : PolyNonneg P) (hQ : PolyNonneg Q) :
    PolyNonneg (P * Q) := fun m => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hP p.1) (hQ p.2)

lemma PolyNonneg.pow {P : ℝ[X]} (hP : PolyNonneg P) : ∀ k : ℕ, PolyNonneg (P ^ k)
  | 0 => by simpa using polyNonneg_C (zero_le_one' ℝ)
  | k + 1 => by rw [pow_succ]; exact (hP.pow k).mul hP

lemma PolyLE.trans {P Q R : ℝ[X]} (h₁ : PolyLE P Q) (h₂ : PolyLE Q R) : PolyLE P R := by
  intro m
  have h : (R - P).coeff m = (R - Q).coeff m + (Q - P).coeff m := by
    simp only [coeff_sub]; ring
  rw [h]; exact add_nonneg (h₂ m) (h₁ m)

lemma PolyLE.add {P₁ Q₁ P₂ Q₂ : ℝ[X]} (h₁ : PolyLE P₁ Q₁) (h₂ : PolyLE P₂ Q₂) :
    PolyLE (P₁ + P₂) (Q₁ + Q₂) := by
  intro m
  have h : (Q₁ + Q₂ - (P₁ + P₂)).coeff m = (Q₁ - P₁).coeff m + (Q₂ - P₂).coeff m := by
    simp only [coeff_add, coeff_sub]; ring
  rw [h]; exact add_nonneg (h₁ m) (h₂ m)

lemma PolyLE.mul_left {R P Q : ℝ[X]} (hR : PolyNonneg R) (hPQ : PolyLE P Q) :
    PolyLE (R * P) (R * Q) := by
  unfold PolyLE
  rw [← mul_sub]
  exact hR.mul hPQ

lemma PolyLE.mul_right {P Q R : ℝ[X]} (hPQ : PolyLE P Q) (hR : PolyNonneg R) :
    PolyLE (P * R) (Q * R) := by
  unfold PolyLE
  rw [← sub_mul]
  exact hPQ.mul hR

/-- Exact scaled binomial coefficient formula for `(X + 2)^N` without natural subtraction! -/
lemma two_pow_mul_coeff_X_add_two_pow :
    ∀ (N m : ℕ), (2 : ℝ) ^ m * ((X + C (2 : ℝ)) ^ N).coeff m =
      (2 : ℝ) ^ N * (Nat.choose N m : ℝ)
  | 0, 0 => by simp
  | 0, m + 1 => by simp [coeff_one]
  | N + 1, 0 => by
    rw [pow_succ ((X + C (2 : ℝ))) N]
    have hc : (((X + C (2 : ℝ)) ^ N * (X + C (2 : ℝ)))).coeff 0 =
        2 * ((X + C (2 : ℝ)) ^ N).coeff 0 := by
      rw [mul_add, coeff_add, coeff_mul_X_zero, coeff_mul_C]
      ring
    rw [hc, pow_zero, one_mul]
    have ih := two_pow_mul_coeff_X_add_two_pow N 0
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one] at ih ⊢
    rw [ih, pow_succ]; ring
  | N + 1, m + 1 => by
    rw [pow_succ ((X + C (2 : ℝ))) N]
    have hc : (((X + C (2 : ℝ)) ^ N * (X + C (2 : ℝ)))).coeff (m + 1) =
        ((X + C (2 : ℝ)) ^ N).coeff m + 2 * ((X + C (2 : ℝ)) ^ N).coeff (m + 1) := by
      rw [mul_add, coeff_add, coeff_mul_X, coeff_mul_C]
      ring
    rw [hc]
    have ih0 := two_pow_mul_coeff_X_add_two_pow N m
    have ih1 := two_pow_mul_coeff_X_add_two_pow N (m + 1)
    have hsplit : (2 : ℝ) ^ (m + 1) * (((X + C (2 : ℝ)) ^ N).coeff m +
        2 * ((X + C (2 : ℝ)) ^ N).coeff (m + 1)) =
        2 * ((2 : ℝ) ^ m * ((X + C (2 : ℝ)) ^ N).coeff m) +
        2 * ((2 : ℝ) ^ (m + 1) * ((X + C (2 : ℝ)) ^ N).coeff (m + 1)) := by
      rw [pow_succ]; ring
    rw [hsplit, ih0, ih1, Nat.choose_succ_succ]
    push_cast; rw [pow_succ]; ring

/-- Elementary binomial absorption identity `(r + 1) * C(M, r + 1) = (M - r) * C(M, r)`. -/
lemma choose_succ_absorp : ∀ (M r : ℕ), r ≤ M →
    (r + 1) * Nat.choose M (r + 1) = (M - r) * Nat.choose M r
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | M + 1, 0, _ => by simp
  | M + 1, r + 1, hr => by
    have hrM : r ≤ M := by omega
    have ih0 := choose_succ_absorp M r hrM
    have hstep2 : (r + 2) * Nat.choose M (r + 2) + Nat.choose M (r + 1) =
        (M - r) * Nat.choose M (r + 1) := by
      by_cases hlt : r + 1 ≤ M
      · have ih1 := choose_succ_absorp M (r + 1) hlt
        calc (r + 2) * Nat.choose M (r + 2) + Nat.choose M (r + 1)
            = (M - (r + 1)) * Nat.choose M (r + 1) + Nat.choose M (r + 1) := by rw [ih1]
          _ = ((M - (r + 1)) + 1) * Nat.choose M (r + 1) := by ring
          _ = (M - r) * Nat.choose M (r + 1) := by congr 1; omega
      · have heq : M = r := by omega
        rw [heq, Nat.choose_eq_zero_of_lt (by omega : r < r + 2),
          Nat.choose_eq_zero_of_lt (by omega : r < r + 1)]
        simp
    calc (r + 1 + 1) * Nat.choose (M + 1) (r + 1 + 1)
        = (r + 2) * (Nat.choose M (r + 1) + Nat.choose M (r + 2)) := by
          rw [Nat.choose_succ_succ]
      _ = ((r + 1) * Nat.choose M (r + 1)) +
          ((r + 2) * Nat.choose M (r + 2) + Nat.choose M (r + 1)) := by ring
      _ = (M - r) * Nat.choose M r + (M - r) * Nat.choose M (r + 1) := by rw [ih0, hstep2]
      _ = (M + 1 - (r + 1)) * Nat.choose (M + 1) (r + 1) := by
          rw [Nat.add_sub_add_right, ← mul_add, ← Nat.choose_succ_succ]

lemma coeff_X_sub_two_sq_mul (P : ℝ[X]) :
    (((X - C (2 : ℝ)) ^ 2 * P).coeff 0 = 4 * P.coeff 0) ∧
    (((X - C (2 : ℝ)) ^ 2 * P).coeff 1 = -4 * P.coeff 0 + 4 * P.coeff 1) ∧
    (∀ m : ℕ, ((X - C (2 : ℝ)) ^ 2 * P).coeff (m + 2) =
      P.coeff m - 4 * P.coeff (m + 1) + 4 * P.coeff (m + 2)) := by
  have hX2eq : (X - C (2 : ℝ)) ^ 2 = X ^ 2 - C 4 * X + C 4 := by
    have h2a : (C (2 : ℝ) : ℝ[X]) + C 2 = C 4 := by rw [← C_add]; norm_num
    have h2m : (C (2 : ℝ) : ℝ[X]) * C 2 = C 4 := by rw [← C_mul]; norm_num
    calc (X - C (2 : ℝ)) ^ 2
        = X ^ 2 - (C (2 : ℝ) + C 2) * X + C (2 : ℝ) * C 2 := by ring
      _ = X ^ 2 - C 4 * X + C 4 := by rw [h2a, h2m]
  have hsq : (X - C (2 : ℝ)) ^ 2 * P = P * X ^ 2 - C 4 * (P * X) + C 4 * P := by
    rw [hX2eq]; ring
  rw [hsq]
  refine ⟨?_, ?_, fun m => ?_⟩
  · have h0a : (P * X ^ 2).coeff 0 = 0 := by
      rw [pow_two, ← mul_assoc, coeff_mul_X_zero]
    simp only [coeff_add, coeff_sub, h0a, coeff_C_mul, coeff_mul_X_zero]
    ring
  · have hX2 : (P * X ^ 2).coeff 1 = 0 := by
      rw [pow_two, ← mul_assoc, coeff_mul_X, coeff_mul_X_zero]
    simp only [coeff_add, coeff_sub, hX2, coeff_C_mul, coeff_mul_X]
    ring
  · have hX2 : (P * X ^ 2).coeff (m + 2) = P.coeff m := by
      rw [pow_two, ← mul_assoc, coeff_mul_X, coeff_mul_X]
    simp only [coeff_add, coeff_sub, hX2, coeff_C_mul, coeff_mul_X]

/-- Key quadratic-binomial positivity inequality:
    `(z - 2)^2 (z + 2)^{2k} + (1 / (2k + 1)) (z + 2)^{2k + 2} ≽ 0` for all `k ≥ 0`! -/
theorem quad_shift_nonneg (k : ℕ) :
    PolyNonneg ((X - C (2 : ℝ)) ^ 2 * (X + C (2 : ℝ)) ^ (2 * k) +
      C (1 / (2 * (k : ℝ) + 1)) * (X + C (2 : ℝ)) ^ (2 * k + 2)) := by
  intro m
  let M : ℕ := 2 * k
  let P : ℝ[X] := (X + C (2 : ℝ)) ^ M
  let P2 : ℝ[X] := (X + C (2 : ℝ)) ^ (M + 2)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcastM : 2 * (k : ℝ) + 1 = (M : ℝ) + 1 := by simp [M]
  rw [hcastM, coeff_add, coeff_C_mul]
  suffices hscaled : 0 ≤ ((M : ℝ) + 1) * ((2 : ℝ) ^ m * (((X - C (2 : ℝ)) ^ 2 * P).coeff m)) +
      (2 : ℝ) ^ m * (P2.coeff m) by
    have hdiv : (((X - C (2 : ℝ)) ^ 2 * P).coeff m +
        1 / ((M : ℝ) + 1) * P2.coeff m) =
        (((M : ℝ) + 1) * ((2 : ℝ) ^ m * (((X - C (2 : ℝ)) ^ 2 * P).coeff m)) +
          (2 : ℝ) ^ m * (P2.coeff m)) / (((M : ℝ) + 1) * (2 : ℝ) ^ m) := by
      field_simp [ne_of_gt hM1_pos, ne_of_gt h2m_pos]
    change 0 ≤ ((X - C (2 : ℝ)) ^ 2 * P).coeff m + 1 / ((M : ℝ) + 1) * P2.coeff m
    rw [hdiv]
    exact div_nonneg hscaled (mul_nonneg (le_of_lt hM1_pos) (le_of_lt h2m_pos))
  have ⟨hc0, hc1, hc2⟩ := coeff_X_sub_two_sq_mul P
  rcases m with _ | _ | m
  · rw [hc0]
    have b0 := two_pow_mul_coeff_X_add_two_pow M 0
    have b2 := two_pow_mul_coeff_X_add_two_pow (M + 2) 0
    simp only [P, P2, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one] at b0 b2 ⊢
    rw [b0, b2]
    positivity
  · rw [hc1]
    have b0 := two_pow_mul_coeff_X_add_two_pow M 0
    have b1 := two_pow_mul_coeff_X_add_two_pow M 1
    have b2 := two_pow_mul_coeff_X_add_two_pow (M + 2) 1
    simp only [zero_add, pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, mul_one] at b0 b1 b2 ⊢
    have hlin : (2 : ℝ) * (-4 * P.coeff 0 + 4 * P.coeff 1) =
        -8 * P.coeff 0 + 4 * (2 * P.coeff 1) := by ring
    change 0 ≤ ((M : ℝ) + 1) * (2 * (-4 * P.coeff 0 + 4 * P.coeff 1)) + 2 * P2.coeff 1
    rw [hlin, show P.coeff 0 = (2 : ℝ) ^ M from b0,
      show 2 * P.coeff 1 = (2 : ℝ) ^ M * (M : ℝ) from b1,
      show 2 * P2.coeff 1 = (2 : ℝ) ^ (M + 2) * ((M + 2 : ℕ) : ℝ) from b2]
    have hident : ((M : ℝ) + 1) * (-8 * (2 : ℝ) ^ M + 4 * ((2 : ℝ) ^ M * (M : ℝ))) +
        (2 : ℝ) ^ (M + 2) * ((M + 2 : ℕ) : ℝ) = (2 : ℝ) ^ M * (4 * (M : ℝ) ^ 2) := by
      push_cast; rw [pow_add]; norm_num; ring
    rw [hident]
    positivity
  · rw [hc2 m]
    by_cases hmM : m ≤ M
    · have b0 := two_pow_mul_coeff_X_add_two_pow M m
      have b1 := two_pow_mul_coeff_X_add_two_pow M (m + 1)
      have b2 := two_pow_mul_coeff_X_add_two_pow M (m + 2)
      have bp2 := two_pow_mul_coeff_X_add_two_pow (M + 2) (m + 2)
      have hscale3 : (2 : ℝ) ^ (m + 2) * (P.coeff m - 4 * P.coeff (m + 1) + 4 * P.coeff (m + 2)) =
          4 * ((2 : ℝ) ^ m * P.coeff m) - 8 * ((2 : ℝ) ^ (m + 1) * P.coeff (m + 1)) +
          4 * ((2 : ℝ) ^ (m + 2) * P.coeff (m + 2)) := by
        rw [pow_add, pow_succ]; norm_num; ring
      change 0 ≤ ((M : ℝ) + 1) * ((2 : ℝ) ^ (m + 2) *
        (P.coeff m - 4 * P.coeff (m + 1) + 4 * P.coeff (m + 2))) +
        (2 : ℝ) ^ (m + 2) * P2.coeff (m + 2)
      rw [hscale3, show (2 : ℝ) ^ m * P.coeff m = (2 : ℝ) ^ M * (Nat.choose M m : ℝ) from b0,
        show (2 : ℝ) ^ (m + 1) * P.coeff (m + 1) = (2 : ℝ) ^ M * (Nat.choose M (m + 1) : ℝ) from b1,
        show (2 : ℝ) ^ (m + 2) * P.coeff (m + 2) = (2 : ℝ) ^ M * (Nat.choose M (m + 2) : ℝ) from b2,
        show (2 : ℝ) ^ (m + 2) * P2.coeff (m + 2) = (2 : ℝ) ^ (M + 2) * (Nat.choose (M + 2) (m + 2) : ℝ) from bp2]
      have hpas : (Nat.choose (M + 2) (m + 2) : ℝ) =
          (Nat.choose M m : ℝ) + 2 * (Nat.choose M (m + 1) : ℝ) + (Nat.choose M (m + 2) : ℝ) := by
        have hp : Nat.choose (M + 2) (m + 2) =
            Nat.choose M m + 2 * Nat.choose M (m + 1) + Nat.choose M (m + 2) := by
          rw [Nat.choose_succ_succ (M + 1) (m + 1), Nat.choose_succ_succ M m,
            Nat.choose_succ_succ M (m + 1)]
          ring
        exact_mod_cast hp
      rw [hpas]
      let c0 : ℝ := (Nat.choose M m : ℝ)
      let c1 : ℝ := (Nat.choose M (m + 1) : ℝ)
      let c2 : ℝ := (Nat.choose M (m + 2) : ℝ)
      have hab1 : ((m : ℝ) + 1) * c1 = ((M : ℝ) - (m : ℝ)) * c0 := by
        dsimp only [c0, c1]
        have h := choose_succ_absorp M m hmM
        have hc : (((m + 1) * Nat.choose M (m + 1) : ℕ) : ℝ) =
            (((M - m) * Nat.choose M m : ℕ) : ℝ) := by exact_mod_cast h
        push_cast [Nat.cast_sub hmM] at hc
        exact hc
      have hab2 : ((m : ℝ) + 2) * c2 = ((M : ℝ) - (m : ℝ) - 1) * c1 := by
        dsimp only [c1, c2]
        by_cases hm1 : m + 1 ≤ M
        · have h := choose_succ_absorp M (m + 1) hm1
          have hc : (((m + 1 + 1) * Nat.choose M (m + 1 + 1) : ℕ) : ℝ) =
              (((M - (m + 1)) * Nat.choose M (m + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast [Nat.cast_sub hm1] at hc
          linarith
        · have heq : m = M := by omega
          rw [heq, Nat.choose_eq_zero_of_lt (by omega : M < M + 2),
            Nat.choose_eq_zero_of_lt (by omega : M < M + 1)]
          simp
      have hm12_pos : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
      change 0 ≤ ((M : ℝ) + 1) * (4 * ((2 : ℝ) ^ M * c0) - 8 * ((2 : ℝ) ^ M * c1) +
          4 * ((2 : ℝ) ^ M * c2)) + (2 : ℝ) ^ (M + 2) * (c0 + 2 * c1 + c2)
      suffices hmul : 0 ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
          (((M : ℝ) + 1) *
            (4 * ((2 : ℝ) ^ M * c0) - 8 * ((2 : ℝ) ^ M * c1) + 4 * ((2 : ℝ) ^ M * c2)) +
           (2 : ℝ) ^ (M + 2) * (c0 + 2 * c1 + c2)) by
        exact nonneg_of_mul_nonneg_right hmul hm12_pos
      have hsq_id : (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
          (((M : ℝ) + 1) *
            (4 * ((2 : ℝ) ^ M * c0) - 8 * ((2 : ℝ) ^ M * c1) + 4 * ((2 : ℝ) ^ M * c2)) +
           (2 : ℝ) ^ (M + 2) * (c0 + 2 * c1 + c2)) =
          4 * (2 : ℝ) ^ M * c0 * ((M : ℝ) + 1) * (2 * (m : ℝ) + 2 - (M : ℝ)) ^ 2 := by
        rw [pow_add]; norm_num
        calc (((m : ℝ) + 1) * ((m : ℝ) + 2)) *
            (((M : ℝ) + 1) *
              (4 * ((2 : ℝ) ^ M * c0) - 8 * ((2 : ℝ) ^ M * c1) + 4 * ((2 : ℝ) ^ M * c2)) +
             ((2 : ℝ) ^ M * 4) * (c0 + 2 * c1 + c2))
            = 4 * (2 : ℝ) ^ M * (
                ((M : ℝ) + 2) * ((m : ℝ) + 1) * ((m : ℝ) + 2) * c0 -
                2 * (M : ℝ) * ((m : ℝ) + 2) * (((m : ℝ) + 1) * c1) +
                ((M : ℝ) + 2) * ((m : ℝ) + 1) * (((m : ℝ) + 2) * c2)) := by
              ring
          _ = 4 * (2 : ℝ) ^ M * (
                ((M : ℝ) + 2) * ((m : ℝ) + 1) * ((m : ℝ) + 2) * c0 -
                2 * (M : ℝ) * ((m : ℝ) + 2) * (((m : ℝ) + 1) * c1) +
                ((M : ℝ) + 2) * ((M : ℝ) - (m : ℝ) - 1) * (((m : ℝ) + 1) * c1)) := by
              rw [hab2]; ring
          _ = 4 * (2 : ℝ) ^ M * c0 * ((M : ℝ) + 1) * (2 * (m : ℝ) + 2 - (M : ℝ)) ^ 2 := by
              rw [hab1]; ring
      rw [hsq_id]
      have hc0_nn : 0 ≤ c0 := Nat.cast_nonneg _
      positivity
    · have hgt : M < m := by omega
      have z0 : P.coeff m = 0 := by
        have b := two_pow_mul_coeff_X_add_two_pow M m
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero] at b
        exact (mul_eq_zero.mp b).resolve_left (by positivity)
      have z1 : P.coeff (m + 1) = 0 := by
        have b := two_pow_mul_coeff_X_add_two_pow M (m + 1)
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero] at b
        exact (mul_eq_zero.mp b).resolve_left (by positivity)
      have z2 : P.coeff (m + 2) = 0 := by
        have b := two_pow_mul_coeff_X_add_two_pow M (m + 2)
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero] at b
        exact (mul_eq_zero.mp b).resolve_left (by positivity)
      have zp2 : P2.coeff (m + 2) = 0 := by
        have b := two_pow_mul_coeff_X_add_two_pow (M + 2) (m + 2)
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero] at b
        exact (mul_eq_zero.mp b).resolve_left (by positivity)
      simp [z0, z1, z2, zp2]

/-! ## 2. Shifted fourteen-dimensional example Polynomials & Formal `s ∈ [0, 1]` Integral Factorization -/

/-- `Q(z) = (z - 1)(z - 4) = z^2 - 5z + 4`. -/
def Q_poly : ℝ[X] := (X - C 1) * (X - C 4)

/-- Shifted `tildeU(z) = z U(z) = (z + 2)^2 / 9`. -/
def tildeU : ℝ[X] := C (1 / 9 : ℝ) * (X + C 2) ^ 2

/-- Shifted `tildeH(z) = z^2 H(z) = Q(z)(z - 2)^2`. -/
def tildeH : ℝ[X] := Q_poly * (X - C 2) ^ 2

/-- Perturbation amplitude `ε = 1 / 1000`. -/
def eps14 : ℝ := 1 / 1000

/-- Shifted source polynomial `tildeA(z) = z^3 A(z) = tildeU(z)^3`. -/
def tildeA : ℝ[X] := tildeU ^ 3

/-- Shifted target polynomial `tildeB(z) = z^3 B(z) = tildeU(z)(tildeU(z)^2 - ε tildeH(z))`. -/
def tildeB : ℝ[X] := tildeU * (tildeU ^ 2 - C eps14 * tildeH)

/-- Interpolating factor `tildeV(s) = tildeU^2 - (1 - s) ε tildeH`. -/
def tildeV (s : ℝ) : ℝ[X] := tildeU ^ 2 - C ((1 - s) * eps14) * tildeH

lemma Q_poly_expand : Q_poly = X ^ 2 - C (5 : ℝ) * X + C (4 : ℝ) := by
  unfold Q_poly
  calc (X - C (1 : ℝ)) * (X - C 4)
      = X ^ 2 - (C (1 : ℝ) + C 4) * X + C (1 : ℝ) * C 4 := by ring
    _ = X ^ 2 - C (5 : ℝ) * X + C (4 : ℝ) := by
      simp only [← C_add, ← C_mul]; norm_num

lemma tildeU_expand : tildeU = C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ) := by
  unfold tildeU
  calc C (1 / 9 : ℝ) * (X + C (2 : ℝ)) ^ 2
      = C (1 / 9 : ℝ) * X ^ 2 + (C (1 / 9 : ℝ) * (C 2 + C 2)) * X +
          C (1 / 9 : ℝ) * (C 2 * C 2) := by ring
    _ = C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ) := by
      simp only [← C_add, ← C_mul]; norm_num

lemma tildeU_sq_expand :
    tildeU ^ 2 = C (1 / 81 : ℝ) * X ^ 4 + C (8 / 81 : ℝ) * X ^ 3 + C (24 / 81 : ℝ) * X ^ 2 +
      C (32 / 81 : ℝ) * X + C (16 / 81 : ℝ) := by
  rw [tildeU_expand]
  calc (C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ)) ^ 2
      = (C (1 / 9 : ℝ) * C (1 / 9)) * X ^ 4 +
        (C (1 / 9 : ℝ) * C (4 / 9) + C (4 / 9) * C (1 / 9)) * X ^ 3 +
        (C (1 / 9 : ℝ) * C (4 / 9) + C (4 / 9) * C (4 / 9) + C (4 / 9) * C (1 / 9)) * X ^ 2 +
        (C (4 / 9 : ℝ) * C (4 / 9) + C (4 / 9) * C (4 / 9)) * X +
        (C (4 / 9 : ℝ) * C (4 / 9)) := by ring
    _ = _ := by simp only [← C_add, ← C_mul]; norm_num

lemma tildeH_expand :
    tildeH = X ^ 4 - C (9 : ℝ) * X ^ 3 + C (28 : ℝ) * X ^ 2 - C (36 : ℝ) * X + C (16 : ℝ) := by
  unfold tildeH
  rw [Q_poly_expand]
  have hsq : (X - C (2 : ℝ)) ^ 2 = X ^ 2 - C (4 : ℝ) * X + C (4 : ℝ) := by
    calc (X - C (2 : ℝ)) ^ 2
        = X ^ 2 - (C (2 : ℝ) + C 2) * X + C (2 : ℝ) * C 2 := by ring
      _ = X ^ 2 - C (4 : ℝ) * X + C (4 : ℝ) := by simp only [← C_add, ← C_mul]; norm_num
  rw [hsq]
  calc (X ^ 2 - C (5 : ℝ) * X + C 4) * (X ^ 2 - C (4 : ℝ) * X + C 4)
      = X ^ 4 - (C (4 : ℝ) + C 5) * X ^ 3 + (C (4 : ℝ) + C 5 * C 4 + C 4) * X ^ 2 -
        (C (5 : ℝ) * C 4 + C 4 * C 4) * X + C (4 : ℝ) * C 4 := by ring
    _ = _ := by simp only [← C_add, ← C_mul]; norm_num

lemma polyNonneg_tildeU : PolyNonneg tildeU := by
  unfold tildeU
  exact (polyNonneg_C (by norm_num)).mul ((polyNonneg_X.add (polyNonneg_C (by norm_num))).pow 2)

lemma tildeU_sub_X_eq : tildeU - X = C (1 / 9 : ℝ) * Q_poly := by
  rw [tildeU_expand, Q_poly_expand]
  have h59 : C (4 / 9 : ℝ) - C (1 : ℝ) = - (C (1 / 9 : ℝ) * C (5 : ℝ)) := by
    rw [← C_sub, ← C_mul, ← C_neg]; norm_num
  have h49 : C (4 / 9 : ℝ) = C (1 / 9 : ℝ) * C (4 : ℝ) := by
    rw [← C_mul]; norm_num
  calc C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ) - X
      = C (1 / 9 : ℝ) * X ^ 2 + (C (4 / 9 : ℝ) - C 1) * X + C (4 / 9 : ℝ) := by
        rw [C_1]; ring
    _ = C (1 / 9 : ℝ) * (X ^ 2 - C (5 : ℝ) * X + C 4) := by
        rw [h59, h49]; ring

lemma quad_tildeU_nonneg (k : ℕ) :
    PolyNonneg ((X - C 2) ^ 2 * tildeU ^ k + C (9 / (2 * (k : ℝ) + 1)) * tildeU ^ (k + 1)) := by
  have hfac : (X - C 2) ^ 2 * tildeU ^ k + C (9 / (2 * (k : ℝ) + 1)) * tildeU ^ (k + 1) =
      C ((1 / 9 : ℝ) ^ k) * ((X - C (2 : ℝ)) ^ 2 * (X + C (2 : ℝ)) ^ (2 * k) +
        C (1 / (2 * (k : ℝ) + 1)) * (X + C (2 : ℝ)) ^ (2 * k + 2)) := by
    unfold tildeU
    rw [mul_pow, mul_pow, ← C_pow, ← C_pow, pow_succ ((1 / 9 : ℝ)) k,
      ← pow_mul, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add _ (2 * k) 2]
    have hc9 : C (9 / (2 * (k : ℝ) + 1)) * C ((1 / 9 : ℝ) ^ k * (1 / 9)) =
        C ((1 / 9 : ℝ) ^ k) * C (1 / (2 * (k : ℝ) + 1)) := by
      rw [← C_mul, ← C_mul]; congr 1; ring
    calc (X - C (2 : ℝ)) ^ 2 * (C ((1 / 9 : ℝ) ^ k) * (X + C 2) ^ (2 * k)) +
          C (9 / (2 * (k : ℝ) + 1)) *
            (C ((1 / 9 : ℝ) ^ k * (1 / 9)) * ((X + C 2) ^ (2 * k) * (X + C 2) ^ 2))
        = (X - C (2 : ℝ)) ^ 2 * (C ((1 / 9 : ℝ) ^ k) * (X + C 2) ^ (2 * k)) +
          (C (9 / (2 * (k : ℝ) + 1)) * C ((1 / 9 : ℝ) ^ k * (1 / 9))) *
            ((X + C 2) ^ (2 * k) * (X + C 2) ^ 2) := by ring
      _ = _ := by rw [hc9]; ring
  rw [hfac]
  exact (polyNonneg_C (by positivity)).mul (quad_shift_nonneg k)

/-- `tildeV(s) ≽ (9 / 10) tildeU^2` for all `s ∈ [0, 1]`. -/
lemma tildeV_ge_nine_tenths {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    PolyLE (C (9 / 10 : ℝ) * tildeU ^ 2) (tildeV s) := by
  intro m
  have hexp : tildeV s - C (9 / 10 : ℝ) * tildeU ^ 2 =
      C (1 / 810 - (1 - s) / 1000) * X ^ 4 +
      C (8 / 810 + 9 * (1 - s) / 1000) * X ^ 3 +
      C (24 / 810 - 28 * (1 - s) / 1000) * X ^ 2 +
      C (32 / 810 + 36 * (1 - s) / 1000) * X +
      C (16 / 810 - 16 * (1 - s) / 1000) := by
    unfold tildeV eps14
    rw [tildeU_sq_expand, tildeH_expand]
    have c4 : C (1 / 81 : ℝ) - C ((1 - s) * (1 / 1000)) - C (9 / 10 : ℝ) * C (1 / 81) =
        C (1 / 810 - (1 - s) / 1000) := by
      simp only [← C_mul, ← C_sub]; congr 1; ring
    have c3 : C (8 / 81 : ℝ) + C ((1 - s) * (1 / 1000)) * C 9 - C (9 / 10 : ℝ) * C (8 / 81) =
        C (8 / 810 + 9 * (1 - s) / 1000) := by
      simp only [← C_mul, ← C_add, ← C_sub]; congr 1; ring
    have c2 : C (24 / 81 : ℝ) - C ((1 - s) * (1 / 1000)) * C 28 - C (9 / 10 : ℝ) * C (24 / 81) =
        C (24 / 810 - 28 * (1 - s) / 1000) := by
      simp only [← C_mul, ← C_sub]; congr 1; ring
    have c1 : C (32 / 81 : ℝ) + C ((1 - s) * (1 / 1000)) * C 36 - C (9 / 10 : ℝ) * C (32 / 81) =
        C (32 / 810 + 36 * (1 - s) / 1000) := by
      simp only [← C_mul, ← C_add, ← C_sub]; congr 1; ring
    have c0 : C (16 / 81 : ℝ) - C ((1 - s) * (1 / 1000)) * C 16 - C (9 / 10 : ℝ) * C (16 / 81) =
        C (16 / 810 - 16 * (1 - s) / 1000) := by
      simp only [← C_mul, ← C_sub]; congr 1; ring
    calc (C (1 / 81 : ℝ) * X ^ 4 + C (8 / 81 : ℝ) * X ^ 3 + C (24 / 81 : ℝ) * X ^ 2 +
            C (32 / 81 : ℝ) * X + C (16 / 81 : ℝ)) -
          C ((1 - s) * (1 / 1000)) *
            (X ^ 4 - C (9 : ℝ) * X ^ 3 + C (28 : ℝ) * X ^ 2 - C (36 : ℝ) * X + C 16) -
          C (9 / 10 : ℝ) *
            (C (1 / 81 : ℝ) * X ^ 4 + C (8 / 81 : ℝ) * X ^ 3 + C (24 / 81 : ℝ) * X ^ 2 +
              C (32 / 81 : ℝ) * X + C (16 / 81 : ℝ))
        = (C (1 / 81 : ℝ) - C ((1 - s) * (1 / 1000)) - C (9 / 10 : ℝ) * C (1 / 81)) * X ^ 4 +
          (C (8 / 81 : ℝ) + C ((1 - s) * (1 / 1000)) * C 9 - C (9 / 10 : ℝ) * C (8 / 81)) * X ^ 3 +
          (C (24 / 81 : ℝ) - C ((1 - s) * (1 / 1000)) * C 28 - C (9 / 10 : ℝ) * C (24 / 81)) * X ^ 2 +
          (C (32 / 81 : ℝ) + C ((1 - s) * (1 / 1000)) * C 36 - C (9 / 10 : ℝ) * C (32 / 81)) * X +
          (C (16 / 81 : ℝ) - C ((1 - s) * (1 / 1000)) * C 16 - C (9 / 10 : ℝ) * C (16 / 81)) := by
            ring
      _ = _ := by rw [c4, c3, c2, c1, c0]
  rw [hexp]
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num <;> linarith

lemma polyNonneg_tildeV {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) : PolyNonneg (tildeV s) := by
  have h1 : PolyLE 0 (C (9 / 10 : ℝ) * tildeU ^ 2) := by
    unfold PolyLE; rw [sub_zero]
    exact (polyNonneg_C (by norm_num)).mul (polyNonneg_tildeU.pow 2)
  have h2 := h1.trans (tildeV_ge_nine_tenths hs₀ hs₁)
  unfold PolyLE at h2; rwa [sub_zero] at h2

lemma polyNonneg_tildeA : PolyNonneg tildeA :=
  polyNonneg_tildeU.pow 3

lemma polyNonneg_tildeB : PolyNonneg tildeB := by
  have h : tildeB = tildeU * tildeV 0 := by
    unfold tildeB tildeV; simp
  rw [h]
  exact polyNonneg_tildeU.mul (polyNonneg_tildeV le_rfl zero_le_one)

/-- `tildeU^2 ≽ (4 / 9) X * tildeU` in `ℝ[X]`. -/
lemma tildeU_sq_ge_four_ninths : PolyLE (C (4 / 9 : ℝ) * X * tildeU) (tildeU ^ 2) := by
  intro m
  have hid : tildeU ^ 2 - C (4 / 9 : ℝ) * X * tildeU =
      C (1 / 81 : ℝ) * X ^ 4 + C (4 / 81 : ℝ) * X ^ 3 + C (8 / 81 : ℝ) * X ^ 2 +
      C (16 / 81 : ℝ) * X + C (16 / 81 : ℝ) := by
    rw [tildeU_sq_expand, tildeU_expand]
    calc (C (1 / 81 : ℝ) * X ^ 4 + C (8 / 81 : ℝ) * X ^ 3 + C (24 / 81 : ℝ) * X ^ 2 +
            C (32 / 81 : ℝ) * X + C (16 / 81 : ℝ)) -
          C (4 / 9 : ℝ) * X * (C (1 / 9 : ℝ) * X ^ 2 + C (4 / 9 : ℝ) * X + C (4 / 9 : ℝ))
        = C (1 / 81 : ℝ) * X ^ 4 +
          (C (8 / 81 : ℝ) - C (4 / 9 : ℝ) * C (1 / 9)) * X ^ 3 +
          (C (24 / 81 : ℝ) - C (4 / 9 : ℝ) * C (4 / 9)) * X ^ 2 +
          (C (32 / 81 : ℝ) - C (4 / 9 : ℝ) * C (4 / 9)) * X +
          C (16 / 81 : ℝ) := by ring
      _ = _ := by simp only [← C_mul, ← C_sub]; norm_num
  rw [hid]
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [coeff_X_pow, coeff_X, coeff_C] <;> norm_num

/-- Quotient derivative integrand `tildeW n s` for `n ≥ 2` and `s ∈ [0, 1]`. -/
def tildeW (n : ℕ) (s : ℝ) : ℝ[X] :=
  tildeV s ^ (n - 2) * (
    C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s * tildeU ^ (n - 1) +
    C (((n - 1 : ℕ) : ℝ) * eps14) * (X - C 2) ^ 2 * tildeU ^ (n - 1) *
      (C (1 - s) * X ^ 3 + C s * tildeU ^ 3))

/-- **Positivity of `tildeW n s`**: for all `n ≥ 2` and `s ∈ [0, 1]`, `PolyNonneg (tildeW n s)`! -/
theorem polyNonneg_tildeW {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    PolyNonneg (tildeW n s) := by
  unfold tildeW
  refine ((polyNonneg_tildeV hs₀ hs₁).pow (n - 2)).mul ?_
  let L_inner : ℝ[X] :=
    tildeU ^ (n - 1) * (
      C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s -
      C (9 * eps14 / 2) * tildeU * (C (1 - s) * X ^ 3 + C s * tildeU ^ 3))
  have h1 : PolyNonneg L_inner := by
    refine (polyNonneg_tildeU.pow (n - 1)).mul ?_
    have hX12 : PolyNonneg (X ^ 2 + X * tildeU + tildeU ^ 2) :=
      ((polyNonneg_X.pow 2).add (polyNonneg_X.mul polyNonneg_tildeU)).add (polyNonneg_tildeU.pow 2)
    have hstep1 : PolyLE
        (C (1 / 10 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeU ^ 2)
        (C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s) := by
      have ha : C (1 / 10 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeU ^ 2 =
          (C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2)) * (C (9 / 10 : ℝ) * tildeU ^ 2) := by
        have hc : C (1 / 10 : ℝ) = C (1 / 9 : ℝ) * C (9 / 10 : ℝ) := by rw [← C_mul]; norm_num
        rw [hc]; ring
      rw [ha]
      exact PolyLE.mul_left ((polyNonneg_C (by norm_num)).mul hX12) (tildeV_ge_nine_tenths hs₀ hs₁)
    have hstep2 : PolyLE
        (C (9 * eps14 / 2) * tildeU * (C (1 - s) * X ^ 3 + C s * tildeU ^ 3))
        (C (1 / 10 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeU ^ 2) := by
      have hrhs : C (1 / 10 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeU ^ 2 =
          (C (1 / 10 : ℝ) * X ^ 2 * tildeU ^ 2) +
          (C (1 / 10 : ℝ) * tildeU ^ 4) +
          (C (1 / 10 : ℝ) * X * tildeU ^ 3) := by ring
      have hlhs : C (9 * eps14 / 2) * tildeU * (C (1 - s) * X ^ 3 + C s * tildeU ^ 3) =
          (C ((9 * eps14 / 2) * (1 - s)) * X ^ 3 * tildeU) +
          (C ((9 * eps14 / 2) * s) * tildeU ^ 4) + 0 := by
        simp only [C_mul]; ring
      rw [hlhs, hrhs]
      refine (PolyLE.add ?_ ?_).add ?_
      · have hsub1 : PolyLE (C ((9 * eps14 / 2) * (1 - s)) * X ^ 3 * tildeU)
            (C (4 / 90 : ℝ) * X ^ 3 * tildeU) := by
          unfold PolyLE
          have hfac : C (4 / 90 : ℝ) * X ^ 3 * tildeU -
              C ((9 * eps14 / 2) * (1 - s)) * X ^ 3 * tildeU =
              C (4 / 90 - (9 * eps14 / 2) * (1 - s)) * (X ^ 3 * tildeU) := by
            rw [C_sub]; ring
          rw [hfac]
          exact (polyNonneg_C (by unfold eps14; linarith)).mul
            ((polyNonneg_X.pow 3).mul polyNonneg_tildeU)
        have hsub2 : PolyLE (C (4 / 90 : ℝ) * X ^ 3 * tildeU)
            (C (1 / 10 : ℝ) * X ^ 2 * tildeU ^ 2) := by
          have ha : C (4 / 90 : ℝ) * X ^ 3 * tildeU =
              (C (1 / 10 : ℝ) * X ^ 2) * (C (4 / 9 : ℝ) * X * tildeU) := by
            have hc : C (4 / 90 : ℝ) = C (1 / 10 : ℝ) * C (4 / 9 : ℝ) := by rw [← C_mul]; norm_num
            rw [hc]; ring
          rw [ha]
          exact PolyLE.mul_left ((polyNonneg_C (by norm_num)).mul (polyNonneg_X.pow 2))
            tildeU_sq_ge_four_ninths
        exact hsub1.trans hsub2
      · unfold PolyLE
        have hfac : C (1 / 10 : ℝ) * tildeU ^ 4 - C ((9 * eps14 / 2) * s) * tildeU ^ 4 =
            C (1 / 10 - (9 * eps14 / 2) * s) * tildeU ^ 4 := by
          rw [C_sub]; ring
        rw [hfac]
        exact (polyNonneg_C (by unfold eps14; linarith)).mul (polyNonneg_tildeU.pow 4)
      · unfold PolyLE; rw [sub_zero]
        exact ((polyNonneg_C (by norm_num)).mul polyNonneg_X).mul (polyNonneg_tildeU.pow 3)
    exact hstep2.trans hstep1
  have h2 : PolyLE L_inner (
      C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s * tildeU ^ (n - 1) +
      C (((n - 1 : ℕ) : ℝ) * eps14) * (X - C 2) ^ 2 * tildeU ^ (n - 1) *
        (C (1 - s) * X ^ 3 + C s * tildeU ^ 3)) := by
    unfold PolyLE L_inner
    let a1 : ℝ := 9 / (2 * ((n - 1 : ℕ) : ℝ) + 1)
    let a2 : ℝ := 9 / (2 * ((n + 2 : ℕ) : ℝ) + 1)
    have hdiff :
        (C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s * tildeU ^ (n - 1) +
          C (((n - 1 : ℕ) : ℝ) * eps14) * (X - C 2) ^ 2 * tildeU ^ (n - 1) *
            (C (1 - s) * X ^ 3 + C s * tildeU ^ 3)) -
        (tildeU ^ (n - 1) * (
          C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s -
          C (9 * eps14 / 2) * tildeU * (C (1 - s) * X ^ 3 + C s * tildeU ^ 3))) =
        C (((n - 1 : ℕ) : ℝ) * eps14 * (1 - s)) * X ^ 3 *
          ((X - C 2) ^ 2 * tildeU ^ (n - 1) + C a1 * tildeU ^ n) +
        C ((9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * a1) * (1 - s)) *
          (X ^ 3 * tildeU ^ n) +
        C (((n - 1 : ℕ) : ℝ) * eps14 * s) *
          ((X - C 2) ^ 2 * tildeU ^ (n + 2) + C a2 * tildeU ^ (n + 3)) +
        C ((9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * a2) * s) *
          tildeU ^ (n + 3) := by
      have hn1 : (n - 1) + 1 = n := by omega
      have hn2 : (n - 1) + 3 = n + 2 := by omega
      have hu_n : tildeU ^ (n - 1) * tildeU = tildeU ^ n := by rw [← pow_succ, hn1]
      have hu_n2 : tildeU ^ (n - 1) * tildeU ^ 3 = tildeU ^ (n + 2) := by rw [← pow_add, hn2]
      have hu_n3 : tildeU ^ (n - 1) * (tildeU * tildeU ^ 3) = tildeU ^ (n + 3) := by
        rw [← mul_assoc, hu_n, ← pow_add]
      have hC1 : C ((9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * a1) * (1 - s)) =
          (C (9 * eps14 / 2) - C (((n - 1 : ℕ) : ℝ) * eps14) * C a1) * C (1 - s) := by
        simp only [C_sub, C_mul]
      have hC2 : C ((9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * a2) * s) =
          (C (9 * eps14 / 2) - C (((n - 1 : ℕ) : ℝ) * eps14) * C a2) * C s := by
        simp only [C_sub, C_mul]
      have hC3 : C (((n - 1 : ℕ) : ℝ) * eps14 * (1 - s)) =
          C (((n - 1 : ℕ) : ℝ) * eps14) * C (1 - s) := by rw [C_mul]
      have hC4 : C (((n - 1 : ℕ) : ℝ) * eps14 * s) =
          C (((n - 1 : ℕ) : ℝ) * eps14) * C s := by rw [C_mul]
      rw [hC1, hC2, hC3, hC4]
      calc (C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s * tildeU ^ (n - 1) +
            C (((n - 1 : ℕ) : ℝ) * eps14) * (X - C 2) ^ 2 * tildeU ^ (n - 1) *
              (C (1 - s) * X ^ 3 + C s * tildeU ^ 3)) -
           (tildeU ^ (n - 1) * (
            C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeV s -
            C (9 * eps14 / 2) * tildeU * (C (1 - s) * X ^ 3 + C s * tildeU ^ 3)))
          = C (((n - 1 : ℕ) : ℝ) * eps14) * C (1 - s) * X ^ 3 * ((X - C 2) ^ 2 * tildeU ^ (n - 1)) +
            C (9 * eps14 / 2) * C (1 - s) * X ^ 3 * (tildeU ^ (n - 1) * tildeU) +
            C (((n - 1 : ℕ) : ℝ) * eps14) * C s * ((X - C 2) ^ 2 * (tildeU ^ (n - 1) * tildeU ^ 3)) +
            C (9 * eps14 / 2) * C s * (tildeU ^ (n - 1) * (tildeU * tildeU ^ 3)) := by ring
        _ = _ := by rw [hu_n, hu_n2, hu_n3]; ring
    rw [hdiff]
    have hn1_eq : (n - 1) + 1 = n := by omega
    have q1 : PolyNonneg ((X - C 2) ^ 2 * tildeU ^ (n - 1) + C a1 * tildeU ^ n) := by
      have hq := quad_tildeU_nonneg (n - 1)
      rwa [hn1_eq] at hq
    have q2 : PolyNonneg ((X - C 2) ^ 2 * tildeU ^ (n + 2) + C a2 * tildeU ^ (n + 3)) :=
      quad_tildeU_nonneg (n + 2)
    have hc1 : 0 ≤ ((n - 1 : ℕ) : ℝ) * eps14 * (1 - s) := by
      unfold eps14; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by linarith)
    have hc2 : 0 ≤ (9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * a1) * (1 - s) := by
      refine mul_nonneg ?_ (by linarith)
      dsimp only [a1]
      have hd : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) + 1 := by positivity
      have hle : ((n - 1 : ℕ) : ℝ) * (9 / (2 * ((n - 1 : ℕ) : ℝ) + 1)) ≤ 9 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hfac : 9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * (9 / (2 * ((n - 1 : ℕ) : ℝ) + 1)) =
          eps14 * (9 / 2 - ((n - 1 : ℕ) : ℝ) * (9 / (2 * ((n - 1 : ℕ) : ℝ) + 1))) := by ring
      rw [hfac]
      exact mul_nonneg (by unfold eps14; norm_num) (by linarith)
    have hc3 : 0 ≤ ((n - 1 : ℕ) : ℝ) * eps14 * s := by
      unfold eps14; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) hs₀
    have hc4 : 0 ≤ (9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * a2) * s := by
      refine mul_nonneg ?_ hs₀
      dsimp only [a2]
      have hd : (0 : ℝ) < 2 * ((n + 2 : ℕ) : ℝ) + 1 := by positivity
      have hcmp : ((n - 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n + 2)
      have hle : ((n - 1 : ℕ) : ℝ) * (9 / (2 * ((n + 2 : ℕ) : ℝ) + 1)) ≤ 9 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hfac : 9 * eps14 / 2 - ((n - 1 : ℕ) : ℝ) * eps14 * (9 / (2 * ((n + 2 : ℕ) : ℝ) + 1)) =
          eps14 * (9 / 2 - ((n - 1 : ℕ) : ℝ) * (9 / (2 * ((n + 2 : ℕ) : ℝ) + 1))) := by ring
      rw [hfac]
      exact mul_nonneg (by unfold eps14; norm_num) (by linarith)
    refine (((((polyNonneg_C hc1).mul (polyNonneg_X.pow 3)).mul q1).add
      ((polyNonneg_C hc2).mul ((polyNonneg_X.pow 3).mul (polyNonneg_tildeU.pow n)))).add
      ((polyNonneg_C hc3).mul q2)).add
      ((polyNonneg_C hc4).mul (polyNonneg_tildeU.pow (n + 3)))
  intro m
  have hm := h2 m
  rw [coeff_sub] at hm
  linarith [h1 m]

/-- Formal `s ∈ [0, 1]` definite integral `int01 : (ℝ[X])[S] → ℝ[X]`. -/
def int01 (P : Polynomial (ℝ[X])) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (1 / ((k : ℝ) + 1)) * P.coeff k

lemma int01_C_mul (Q : ℝ[X]) (W : Polynomial (ℝ[X])) :
    int01 (Polynomial.C Q * W) = Q * int01 W := by
  unfold int01
  let N := max (Polynomial.C Q * W).natDegree W.natDegree + 1
  have h1 : ∑ k ∈ Finset.range ((Polynomial.C Q * W).natDegree + 1),
      C (1 / ((k : ℝ) + 1)) * (Polynomial.C Q * W).coeff k =
      ∑ k ∈ Finset.range N, C (1 / ((k : ℝ) + 1)) * (Polynomial.C Q * W).coeff k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have h2 : ∑ k ∈ Finset.range (W.natDegree + 1), C (1 / ((k : ℝ) + 1)) * W.coeff k =
      ∑ k ∈ Finset.range N, C (1 / ((k : ℝ) + 1)) * W.coeff k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul]; ring

lemma int01_derivative (F : Polynomial (ℝ[X])) :
    int01 (Polynomial.derivative F) = F.eval 1 - F.eval 0 := by
  unfold int01
  let N := max (Polynomial.derivative F).natDegree F.natDegree + 1
  have h1 : ∑ k ∈ Finset.range ((Polynomial.derivative F).natDegree + 1),
      C (1 / ((k : ℝ) + 1)) * (Polynomial.derivative F).coeff k =
      ∑ k ∈ Finset.range N, C (1 / ((k : ℝ) + 1)) * (Polynomial.derivative F).coeff k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h1]
  have hterm : ∀ k : ℕ, C (1 / ((k : ℝ) + 1)) * (Polynomial.derivative F).coeff k = F.coeff (k + 1) := by
    intro k
    rw [coeff_derivative]
    have hnat : ((k : ℝ[X]) + 1) = C ((k : ℝ) + 1) := by
      ext m; rcases m with _ | m <;> simp
    rw [hnat, ← mul_comm (C ((k : ℝ) + 1)), ← mul_assoc, ← C_mul]
    have hinv : (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 1 := one_div_mul_cancel (by positivity)
    rw [hinv, C_1, one_mul]
  simp_rw [hterm]
  have hlt : F.natDegree < N + 1 := by omega
  rw [eval_eq_sum_range' hlt, ← coeff_zero_eq_eval_zero]
  simp only [one_pow, mul_one]
  conv_rhs => rw [Finset.sum_range_succ' _ N, add_sub_cancel_right]

/-- Bivariate shifted polynomial `tildeF_bi n ∈ (ℝ[X])[S]` and `tildeW_bi n ∈ (ℝ[X])[S]`. -/
def tildeV_bi : Polynomial (ℝ[X]) :=
  Polynomial.C (tildeU ^ 2 - C eps14 * tildeH) +
    Polynomial.C (C eps14 * tildeH) * Polynomial.X

def tildeC_bi : Polynomial (ℝ[X]) :=
  Polynomial.C tildeB + Polynomial.C (tildeA - tildeB) * Polynomial.X

def tildeF_bi (n : ℕ) : Polynomial (ℝ[X]) :=
  tildeC_bi ^ (n - 1) * (Polynomial.C (X ^ 3) + Polynomial.C (tildeA - X ^ 3) * Polynomial.X)

def tildeW_bi (n : ℕ) : Polynomial (ℝ[X]) :=
  tildeV_bi ^ (n - 2) * (
    Polynomial.C (C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2) * tildeU ^ (n - 1)) * tildeV_bi +
    Polynomial.C (C (((n - 1 : ℕ) : ℝ) * eps14) * (X - C 2) ^ 2 * tildeU ^ (n - 1)) *
      (Polynomial.C (X ^ 3) + Polynomial.C (tildeU ^ 3 - X ^ 3) * Polynomial.X))

lemma eval_tildeV_bi (s : ℝ) : tildeV_bi.eval (C s) = tildeV s := by
  unfold tildeV_bi tildeV
  rw [eval_add, eval_mul, eval_C, eval_C, eval_X]
  have hc : C ((1 - s) * eps14) = (C 1 - C s) * C eps14 := by
    rw [C_mul, C_sub]
  rw [hc, C_1]; ring

lemma eval_tildeW_bi (n : ℕ) (s : ℝ) : (tildeW_bi n).eval (C s) = tildeW n s := by
  unfold tildeW_bi tildeW
  rw [eval_mul, eval_pow, eval_tildeV_bi, eval_add, eval_mul, eval_C, eval_tildeV_bi,
    eval_mul, eval_C, eval_add, eval_C, eval_mul, eval_C, eval_X]
  have hc : C (1 - s) = C 1 - C s := C_sub
  rw [hc, C_1]; ring

lemma derivative_tildeF_bi_eq {n : ℕ} (hn : 2 ≤ n) :
    Polynomial.derivative (tildeF_bi n) = Polynomial.C Q_poly * tildeW_bi n := by
  unfold tildeF_bi tildeW_bi
  rw [derivative_mul, derivative_pow]
  have hdC : Polynomial.derivative tildeC_bi = Polynomial.C (tildeA - tildeB) := by
    unfold tildeC_bi
    rw [derivative_add, derivative_C, zero_add, derivative_C_mul_X]
  have hdL : Polynomial.derivative (Polynomial.C (X ^ 3) + Polynomial.C (tildeA - X ^ 3) * Polynomial.X) =
      Polynomial.C (tildeA - X ^ 3) := by
    rw [derivative_add, derivative_C, zero_add, derivative_C_mul_X]
  rw [hdC, hdL]
  have hC_eq_UV : tildeC_bi = Polynomial.C tildeU * tildeV_bi := by
    unfold tildeC_bi tildeV_bi
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    have h1 : tildeB = tildeU * (tildeU ^ 2 - C eps14 * tildeH) := rfl
    have h2 : tildeA - tildeB = tildeU * (C eps14 * tildeH) := by
      unfold tildeA tildeB; ring
    rw [h2, h1]
  have hAB : tildeA - tildeB = Q_poly * (C eps14 * tildeU * (X - C 2) ^ 2) := by
    unfold tildeA tildeB tildeH; ring
  have hAX3 : tildeA - X ^ 3 = Q_poly * (C (1 / 9 : ℝ) * (X ^ 2 + X * tildeU + tildeU ^ 2)) := by
    unfold tildeA
    have hcube : tildeU ^ 3 - X ^ 3 = (tildeU - X) * (X ^ 2 + X * tildeU + tildeU ^ 2) := by ring
    rw [hcube, tildeU_sub_X_eq]; ring
  have hcast : ((n - 1 : ℕ) : ℝ[X]) = C ((n - 1 : ℕ) : ℝ) := by
    ext m; rcases m with _ | m <;> simp
  have hn2 : n - 1 - 1 = n - 2 := by omega
  have hn1 : (n - 2) + 1 = n - 1 := by omega
  rw [hcast, hn2, hC_eq_UV, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
  have hU_pow : tildeU ^ (n - 2) * tildeU = tildeU ^ (n - 1) := by rw [← pow_succ, hn1]
  rw [hAB, hAX3]
  have hA_eq : tildeA = tildeU ^ 3 := rfl
  simp only [Polynomial.C_mul]
  have hU_C : Polynomial.C (tildeU ^ (n - 2)) * Polynomial.C tildeU =
      Polynomial.C (tildeU ^ (n - 1)) := by
    rw [← Polynomial.C_mul, hU_pow]
  have hv : tildeV_bi ^ (n - 1) = tildeV_bi ^ (n - 2) * tildeV_bi := by
    rw [← pow_succ, hn1]
  rw [hv]
  have hLin_eq : Polynomial.C (X ^ 3) +
      Polynomial.C Q_poly * (Polynomial.C (C (1 / 9 : ℝ)) *
        Polynomial.C (X ^ 2 + X * tildeU + tildeU ^ 2)) * Polynomial.X =
      Polynomial.C (X ^ 3) + Polynomial.C (tildeU ^ 3 - X ^ 3) * Polynomial.X := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← hAX3, hA_eq]
  rw [hLin_eq]
  calc Polynomial.C (C ((n - 1 : ℕ) : ℝ)) *
          (Polynomial.C (tildeU ^ (n - 2)) * tildeV_bi ^ (n - 2)) *
          (Polynomial.C Q_poly * (Polynomial.C (C eps14) * Polynomial.C tildeU *
            Polynomial.C ((X - C 2) ^ 2))) *
          (Polynomial.C (X ^ 3) + Polynomial.C (tildeU ^ 3 - X ^ 3) * Polynomial.X) +
        (Polynomial.C (tildeU ^ (n - 1)) * (tildeV_bi ^ (n - 2) * tildeV_bi)) *
          (Polynomial.C Q_poly * (Polynomial.C (C (1 / 9 : ℝ)) *
            Polynomial.C (X ^ 2 + X * tildeU + tildeU ^ 2)))
      = Polynomial.C (C ((n - 1 : ℕ) : ℝ)) *
          ((Polynomial.C (tildeU ^ (n - 2)) * Polynomial.C tildeU) * tildeV_bi ^ (n - 2)) *
          (Polynomial.C Q_poly * (Polynomial.C (C eps14) * Polynomial.C ((X - C 2) ^ 2))) *
          (Polynomial.C (X ^ 3) + Polynomial.C (tildeU ^ 3 - X ^ 3) * Polynomial.X) +
        (Polynomial.C (tildeU ^ (n - 1)) * (tildeV_bi ^ (n - 2) * tildeV_bi)) *
          (Polynomial.C Q_poly * (Polynomial.C (C (1 / 9 : ℝ)) *
            Polynomial.C (X ^ 2 + X * tildeU + tildeU ^ 2))) := by ring
    _ = _ := by rw [hU_C]; ring

private lemma hasDerivAt_pow_succ :
    ∀ (k : ℕ) (s : ℝ), HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s
  | 0, s => by
      simp only [zero_add, pow_one, Nat.cast_one, pow_zero, mul_one]
      exact hasDerivAt_id s
  | k + 1, s => by
      have ih := hasDerivAt_pow_succ k s
      have hm := ih.mul (hasDerivAt_id s)
      have hfn : ((fun y : ℝ => y ^ (k + 1)) * id) = (fun y : ℝ => y ^ (k + 1 + 1)) := by
        ext y; change y ^ (k + 1) * y = y ^ (k + 1 + 1); rw [← pow_succ]
      rw [hfn] at hm
      convert hm using 1
      dsimp only [id]
      push_cast; rw [pow_succ]; ring

/-- **Master Shifted Polynomial Factorization Theorem**:
    For every `n ≥ 2`, `tildeA^n - X^3 * tildeB^(n - 1) = Q_poly * R` for an explicit `R ∈ ℝ[X]`
    with all coefficients nonnegative (`PolyNonneg R`)! -/
theorem exists_nonneg_quotient_poly {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℝ[X], PolyNonneg R ∧ tildeA ^ n - X ^ 3 * tildeB ^ (n - 1) = Q_poly * R := by
  let R := int01 (tildeW_bi n)
  refine ⟨R, ?_, ?_⟩
  · intro m
    let W := tildeW_bi n
    let g : ℝ → ℝ := fun s =>
      ∑ k ∈ Finset.range (W.natDegree + 1), (s ^ (k + 1) / ((k : ℝ) + 1)) * (W.coeff k).coeff m
    have hg0 : g 0 = 0 := by
      simp only [g, zero_pow (by omega : _ + 1 ≠ 0), zero_div, zero_mul, Finset.sum_const_zero]
    have hg1 : g 1 = R.coeff m := by
      dsimp only [g, R, int01]
      rw [coeff_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, coeff_C_mul]
    have hderiv : ∀ s : ℝ, HasDerivAt g (((W.eval (C s)).coeff m)) s := by
      intro s
      have hval : (W.eval (C s)).coeff m =
          ∑ k ∈ Finset.range (W.natDegree + 1), s ^ k * (W.coeff k).coeff m := by
        rw [eval_eq_sum_range, coeff_finset_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← C_pow, mul_comm _ (C (s ^ k)), coeff_C_mul]
      rw [hval]
      have hsum := HasDerivAt.sum (u := Finset.range (W.natDegree + 1))
        (A := fun k (x : ℝ) => (x ^ (k + 1) / ((k : ℝ) + 1)) * (W.coeff k).coeff m)
        (A' := fun k => s ^ k * (W.coeff k).coeff m)
        (x := s)
        (fun k _ => by
          have hd1 : HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s :=
            hasDerivAt_pow_succ k s
          have hd2 := (hd1.div_const ((k : ℝ) + 1)).mul_const ((W.coeff k).coeff m)
          have hsimp : (((k + 1 : ℕ) : ℝ) * s ^ k / ((k : ℝ) + 1)) * (W.coeff k).coeff m =
              s ^ k * (W.coeff k).coeff m := by
            push_cast
            rw [mul_div_cancel_left₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)]
          rwa [hsimp] at hd2)
      have heq_g : (∑ i ∈ Finset.range (W.natDegree + 1),
          fun x : ℝ => (x ^ (i + 1) / ((i : ℝ) + 1)) * (W.coeff i).coeff m) = g := by
        ext x; simp [g, Finset.sum_apply]
      rwa [heq_g] at hsum
    have hcont : ContinuousOn g (Set.Icc 0 1) :=
      fun s _ => (hderiv s).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s => (W.eval (C s)).coeff m) zero_lt_one hcont
      (fun s _ => hderiv s)
    rw [hg1, hg0, sub_zero, sub_zero, div_one] at hslope
    rw [← hslope]
    change 0 ≤ ((tildeW_bi n).eval (C ξ)).coeff m
    rw [eval_tildeW_bi]
    exact polyNonneg_tildeW hn (le_of_lt hξ.1) (le_of_lt hξ.2) m
  · have hint := int01_derivative (tildeF_bi n)
    rw [derivative_tildeF_bi_eq hn, int01_C_mul] at hint
    have hev1 : (tildeF_bi n).eval 1 = tildeA ^ n := by
      unfold tildeF_bi tildeC_bi
      simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, mul_one]
      have h1 : tildeB + (tildeA - tildeB) = tildeA := by ring
      have h2 : X ^ 3 + (tildeA - X ^ 3) = tildeA := by ring
      rw [h1, h2, ← pow_succ, show n - 1 + 1 = n by omega]
    have hev0 : (tildeF_bi n).eval 0 = X ^ 3 * tildeB ^ (n - 1) := by
      unfold tildeF_bi tildeC_bi
      simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, mul_zero, add_zero]
      ring
    rw [hev1, hev0] at hint
    exact hint.symm

/-! ## 3. Constructive Finite Two-Row Blackwell Coupling Theorem -/

/-- Call-option gap functional `g_k = ∑_i (l_i - t_i) max(0, r_i - r_k)` at grid index `k`. -/
def callGap {M : ℕ} (r l t : Fin M → ℝ) (k : Fin M) : ℝ :=
  ∑ i : Fin M, (l i - t i) * max 0 (r i - r k)

/-- Active mismatch support `{i | l_i ≠ t_i}`. -/
def disjSupp {M : ℕ} (l t : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.filter (fun i => l i ≠ t i)

/-- Hypothesis bundle for a two-row Blackwell grid pair `(l, t)` over strictly increasing `r`. -/
structure ValidGridPair {M : ℕ} (r l t : Fin M → ℝ) : Prop where
  l_nonneg : ∀ i, 0 ≤ l i
  t_nonneg : ∀ i, 0 ≤ t i
  sum_eq : ∑ i, l i = ∑ i, t i
  mom_eq : ∑ i, r i * l i = ∑ i, r i * t i
  call_nonneg : ∀ k, 0 ≤ callGap r l t k

/-- Nonnegative coupling matrix `C` transporting source `l` to target `t` while preserving `r`. -/
structure IsGridCoupling {M : ℕ} (r l t : Fin M → ℝ) (C : Matrix (Fin M) (Fin M) ℝ) : Prop where
  nonneg : ∀ m k, 0 ≤ C m k
  col_sum : ∀ k, ∑ m, C m k = l k
  row_sum : ∀ m, ∑ k, C m k = t m
  row_mom : ∀ m, ∑ k, r k * C m k = r m * t m

lemma callGap_eq_sum_gt {M : ℕ} {r : Fin M → ℝ} (hr : StrictMono r) (l t : Fin M → ℝ)
    (k : Fin M) :
    callGap r l t k = ∑ i ∈ Finset.univ.filter (fun i => k < i), (l i - t i) * (r i - r k) := by
  unfold callGap
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M => k < i)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => k < i), (l i - t i) * max 0 (r i - r k) =
      ∑ i ∈ Finset.univ.filter (fun i => k < i), (l i - t i) * (r i - r k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [max_eq_right (le_of_lt (sub_pos.mpr (hr hi.2)))]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ k < i), (l i - t i) * max 0 (r i - r k) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter, not_lt] at hi
    rw [max_eq_left (sub_nonpos.mpr (hr.monotone hi.2)), mul_zero]
  rw [h1, h2, add_zero]

/-- Discrete slope identity for `callGap`:
    `callGap r l t k₂ - callGap r l t k₁ = (r k₂ - r k₁) * ∑_{i > k₁} (t i - l i)`
    whenever `k₁.val + 1 = k₂.val`! -/
lemma callGap_succ_sub {M : ℕ} {r : Fin M → ℝ} (hr : StrictMono r) (l t : Fin M → ℝ)
    {k₁ k₂ : Fin M} (hsucc : k₁.val + 1 = k₂.val) :
    callGap r l t k₂ - callGap r l t k₁ =
      (r k₂ - r k₁) * ∑ i ∈ Finset.univ.filter (fun i => k₁ < i), (t i - l i) := by
  rw [callGap_eq_sum_gt hr l t k₂, callGap_eq_sum_gt hr l t k₁]
  have hsub_set : Finset.univ.filter (fun i : Fin M => k₂ < i) ⊆
      Finset.univ.filter (fun i : Fin M => k₁ < i) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, lt_trans (show k₁ < k₂ by exact Fin.lt_def.mpr (by omega)) hi.2⟩
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i => k₂ < i), (l i - t i) * (r i - r k₂) =
      ∑ i ∈ Finset.univ.filter (fun i => k₁ < i), (l i - t i) * (r i - r k₂) := by
    refine Finset.sum_subset hsub_set fun i hi hnot => ?_
    rw [Finset.mem_filter] at hi hnot
    have hik₂ : i = k₂ := by
      apply Fin.ext
      have h1 : k₁.val < i.val := hi.2
      have h2 : ¬ k₂.val < i.val := fun h => hnot ⟨Finset.mem_univ _, h⟩
      omega
    rw [hik₂, sub_self, mul_zero]
  rw [hsum2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Interior-zero splitting lemma: if `min(l_i, t_i) = 0` everywhere, `a = min(disjSupp)`,
    `b = max(disjSupp)`, `a < k < b`, and `callGap r l t k = 0`, then `(l, t)` splits cleanly
    at node `k` into left and right `ValidGridPair`s each of strictly smaller `disjSupp`! -/
lemma split_at_zero_callGap {M : ℕ} {r l t : Fin M → ℝ} (hr : StrictMono r)
    (hvalid : ValidGridPair r l t)
    (hdisj : ∀ i, l i = 0 ∨ t i = 0)
    {a k b : Fin M}
    (ha_mem : a ∈ disjSupp l t) (hb_mem : b ∈ disjSupp l t)
    (hak : a < k) (hkb : k < b) (hgk : callGap r l t k = 0) :
    ∃ lL tL lR tR : Fin M → ℝ,
      ValidGridPair r lL tL ∧ ValidGridPair r lR tR ∧
      (∀ i, lL i + lR i = l i) ∧ (∀ i, tL i + tR i = t i) ∧
      (disjSupp lL tL).card < (disjSupp l t).card ∧
      (disjSupp lR tR).card < (disjSupp l t).card := by
  let SR : ℝ := ∑ i ∈ Finset.univ.filter (fun i => k < i), (t i - l i)
  -- Right neighbor `k_next` (`k.val + 1`) and left neighbor `k_prev` (`k.val - 1`)
  let k_next : Fin M := ⟨k.val + 1, by have := b.isLt; have : k.val < b.val := hkb; omega⟩
  let k_prev : Fin M := ⟨k.val - 1, by have := k.isLt; omega⟩
  have hSR_nonneg : 0 ≤ SR := by
    have hsl := callGap_succ_sub hr l t (k₁ := k) (k₂ := k_next) rfl
    rw [hgk, sub_zero] at hsl
    have hpos : 0 < r k_next - r k := sub_pos.mpr (hr (Fin.lt_def.mpr (by dsimp [k_next]; omega)))
    have hgn : 0 ≤ callGap r l t k_next := hvalid.call_nonneg k_next
    rw [hsl] at hgn
    exact nonneg_of_mul_nonneg_right hgn hpos
  have hSR_prev : ∑ i ∈ Finset.univ.filter (fun i => k_prev < i), (t i - l i) ≤ 0 := by
    have hsl := callGap_succ_sub hr l t (k₁ := k_prev) (k₂ := k)
      (by dsimp [k_prev]; have : a.val < k.val := hak; omega)
    rw [hgk, zero_sub] at hsl
    have hpos : 0 < r k - r k_prev := sub_pos.mpr (hr (Fin.lt_def.mpr
      (by dsimp [k_prev]; have : a.val < k.val := hak; omega)))
    have hgp : 0 ≤ callGap r l t k_prev := hvalid.call_nonneg k_prev
    have hneg : (r k - r k_prev) * ∑ i ∈ Finset.univ.filter (fun i => k_prev < i), (t i - l i) ≤ 0 := by
      linarith
    exact nonpos_of_mul_nonpos_right hneg hpos
  have hsplit_prev : ∑ i ∈ Finset.univ.filter (fun i => k_prev < i), (t i - l i) =
      (t k - l k) + SR := by
    have hset : Finset.univ.filter (fun i : Fin M => k_prev < i) =
        insert k (Finset.univ.filter (fun i : Fin M => k < i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, k_prev]
      have : a.val < k.val := hak
      omega
    rw [hset, Finset.sum_insert (by simp)]
  have hSR_le_diff : SR ≤ l k - t k := by linarith
  have htk_zero : t k = 0 := by
    rcases hdisj k with hlk0 | htk0
    · linarith [hvalid.t_nonneg k]
    · exact htk0
  have hSR_le_lk : SR ≤ l k := by linarith
  let lR : Fin M → ℝ := fun i => if i = k then SR else if k < i then l i else 0
  let tR : Fin M → ℝ := fun i => if k < i then t i else 0
  let lL : Fin M → ℝ := fun i => if i = k then l k - SR else if i < k then l i else 0
  let tL : Fin M → ℝ := fun i => if i < k then t i else 0
  have hl_sum_pw : ∀ i, lL i + lR i = l i := by
    intro i
    dsimp only [lL, lR]
    rcases lt_trichotomy i k with hik | rfl | hki
    · simp [hik, ne_of_lt hik, not_lt.mpr (le_of_lt hik)]
    · simp
    · simp [hki, ne_of_gt hki, not_lt.mpr (le_of_lt hki)]
  have ht_sum_pw : ∀ i, tL i + tR i = t i := by
    intro i
    dsimp only [tL, tR]
    rcases lt_trichotomy i k with hik | rfl | hki
    · simp [hik, not_lt.mpr (le_of_lt hik)]
    · simp [htk_zero]
    · simp [hki, not_lt.mpr (le_of_lt hki)]
  have hR_diff : ∀ i, lR i - tR i = if i = k then SR else if k < i then l i - t i else 0 := by
    intro i; dsimp only [lR, tR]
    rcases lt_trichotomy i k with hik | rfl | hki
    · simp [ne_of_lt hik, not_lt.mpr (le_of_lt hik)]
    · simp
    · simp [hki, ne_of_gt hki]
  have hR_sum_zero : ∑ i : Fin M, (lR i - tR i) = 0 := by
    simp_rw [hR_diff]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M => i = k)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => i = k),
        (if i = k then SR else if k < i then l i - t i else 0) = SR := by
      rw [Finset.filter_eq', ite_true (Finset.mem_univ k), Finset.sum_singleton, ite_true rfl]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i = k),
        (if i = k then SR else if k < i then l i - t i else 0) = -SR := by
      have hrew : ∑ i ∈ Finset.univ.filter (fun i => ¬ i = k),
          (if i = k then SR else if k < i then l i - t i else 0) =
          ∑ i ∈ Finset.univ.filter (fun i => k < i), (l i - t i) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i => ¬ i = k))
          (fun i => k < i)]
        have ha1 : Finset.filter (fun i => k < i) (Finset.filter (fun i => ¬ i = k) Finset.univ) =
            Finset.univ.filter (fun i => k < i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
        rw [ha1]
        have hb1 : ∑ i ∈ Finset.filter (fun i => ¬ k < i) (Finset.filter (fun i => ¬ i = k) Finset.univ),
            (if i = k then SR else if k < i then l i - t i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi.1, hi.2]
        rw [hb1, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        simp [ne_of_gt hi.2, hi.2]
      rw [hrew]
      dsimp only [SR]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, add_neg_cancel]
  have hR_mom_rel : ∑ i : Fin M, (lR i - tR i) * (r i - r k) = 0 := by
    have hrew : ∑ i : Fin M, (lR i - tR i) * (r i - r k) =
        ∑ i ∈ Finset.univ.filter (fun i => k < i), (l i - t i) * (r i - r k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M => k < i)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i => k < i), (lR i - tR i) * (r i - r k) =
          ∑ i ∈ Finset.univ.filter (fun i => k < i), (l i - t i) * (r i - r k) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        rw [hR_diff, ite_false (ne_of_gt hi.2), ite_true hi.2]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ k < i), (lR i - tR i) * (r i - r k) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_filter, not_lt] at hi
        rcases eq_or_lt_of_le hi.2 with rfl | hik
        · simp
        · rw [hR_diff, ite_false (ne_of_lt hik), ite_false (not_lt.mpr (le_of_lt hik)), zero_mul]
      rw [h1, h2, add_zero]
    rw [hrew, ← callGap_eq_sum_gt hr l t k, hgk]
  have hR_mom_zero : ∑ i : Fin M, r i * (lR i - tR i) = 0 := by
    have hid : ∑ i : Fin M, r i * (lR i - tR i) =
        (∑ i : Fin M, (lR i - tR i) * (r i - r k)) + r k * (∑ i : Fin M, (lR i - tR i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hid, hR_mom_rel, hR_sum_zero, mul_zero, add_zero]
  have hR_call_eq : ∀ j : Fin M, callGap r lR tR j = if k ≤ j then callGap r l t j else 0 := by
    intro j
    by_cases hkj : k ≤ j
    · rw [ite_true hkj, callGap_eq_sum_gt hr lR tR j, callGap_eq_sum_gt hr l t j]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      have hki : k < i := lt_of_le_of_lt hkj hi.2
      rw [hR_diff, ite_false (ne_of_gt hki), ite_true hki]
    · rw [ite_false hkj]
      have hjk : j < k := not_le.mp hkj
      unfold callGap
      have hsupp : ∀ i : Fin M, (lR i - tR i) * max 0 (r i - r j) = (lR i - tR i) * (r i - r j) := by
        intro i
        rcases lt_trichotomy i k with hik | rfl | hki
        · rw [hR_diff, ite_false (ne_of_lt hik), ite_false (not_lt.mpr (le_of_lt hik)), zero_mul, zero_mul]
        · rw [max_eq_right (le_of_lt (sub_pos.mpr (hr hjk)))]
        · rw [max_eq_right (le_of_lt (sub_pos.mpr (hr (lt_trans hjk hki))))]
      simp_rw [hsupp]
      have hexp : ∑ i : Fin M, (lR i - tR i) * (r i - r j) =
          (∑ i : Fin M, r i * (lR i - tR i)) - r j * (∑ i : Fin M, (lR i - tR i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hR_mom_zero, hR_sum_zero, mul_zero, sub_zero]
  have hvalidR : ValidGridPair r lR tR := {
    l_nonneg := fun i => by
      dsimp only [lR]; split_ifs
      · exact hSR_nonneg
      · exact hvalid.l_nonneg i
      · exact le_rfl
    t_nonneg := fun i => by
      dsimp only [tR]; split_ifs
      · exact hvalid.t_nonneg i
      · exact le_rfl
    sum_eq := by
      have h := hR_sum_zero; rw [Finset.sum_sub_distrib, sub_eq_zero] at h; exact h
    mom_eq := by
      have h : ∑ i : Fin M, (r i * lR i - r i * tR i) = 0 := by
        simpa [mul_sub] using hR_mom_zero
      rw [Finset.sum_sub_distrib, sub_eq_zero] at h; exact h
    call_nonneg := fun j => by
      rw [hR_call_eq j]; split_ifs
      · exact hvalid.call_nonneg j
      · exact le_rfl
  }
  have hL_diff_add : ∀ i, (lL i - tL i) + (lR i - tR i) = l i - t i := by
    intro i; linarith [hl_sum_pw i, ht_sum_pw i]
  have hvalidL : ValidGridPair r lL tL := {
    l_nonneg := fun i => by
      dsimp only [lL]; split_ifs
      · linarith
      · exact hvalid.l_nonneg i
      · exact le_rfl
    t_nonneg := fun i => by
      dsimp only [tL]; split_ifs
      · exact hvalid.t_nonneg i
      · exact le_rfl
    sum_eq := by
      have h1 : ∑ i, lL i + ∑ i, lR i = ∑ i, l i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hl_sum_pw i
      have h2 : ∑ i, tL i + ∑ i, tR i = ∑ i, t i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => ht_sum_pw i
      linarith [hvalid.sum_eq, hvalidR.sum_eq]
    mom_eq := by
      have h1 : ∑ i, r i * lL i + ∑ i, r i * lR i = ∑ i, r i * l i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, hl_sum_pw]
      have h2 : ∑ i, r i * tL i + ∑ i, r i * tR i = ∑ i, r i * t i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, ht_sum_pw]
      linarith [hvalid.mom_eq, hvalidR.mom_eq]
    call_nonneg := fun j => by
      have hadd_call : callGap r lL tL j + callGap r lR tR j = callGap r l t j := by
        unfold callGap
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_mul, hL_diff_add]
      rw [hR_call_eq j] at hadd_call
      by_cases hkj : k ≤ j
      · rw [ite_true hkj] at hadd_call; linarith
      · rw [ite_false hkj, add_zero] at hadd_call
        rw [hadd_call]; exact hvalid.call_nonneg j
  }
  have hcardL : (disjSupp lL tL).card < (disjSupp l t).card := by
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      dsimp only [lL, tL] at hi
      rcases lt_trichotomy i k with hik | rfl | hki
      · simpa [hik, ne_of_lt hik] using hi
      · simp only [↓reduceIte, lt_irrefl] at hi
        intro hlk_eq
        rw [hlk_eq, htk_zero] at hSR_le_lk
        have hSR0 : SR = 0 := le_antisymm hSR_le_lk hSR_nonneg
        rw [hlk_eq, htk_zero, hSR0, sub_zero] at hi
        exact hi rfl
      · simp [ne_of_gt hki, not_lt.mpr (le_of_lt hki)] at hi
    · have hbL := hsub hb_mem
      simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and, lL, tL] at hbL
      simp [ne_of_gt hkb, not_lt.mpr (le_of_lt hkb)] at hbL
  have hcardR : (disjSupp lR tR).card < (disjSupp l t).card := by
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      dsimp only [lR, tR] at hi
      rcases lt_trichotomy i k with hik | rfl | hki
      · simp [ne_of_lt hik, not_lt.mpr (le_of_lt hik)] at hi
      · simp only [↓reduceIte, lt_irrefl] at hi
        intro hlk_eq
        rw [hlk_eq, htk_zero] at hSR_le_lk
        exact hi (le_antisymm hSR_le_lk hSR_nonneg)
      · simpa [hki, ne_of_gt hki] using hi
    · have haR := hsub ha_mem
      simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and, lR, tR] at haR
      simp [ne_of_lt hak, not_lt.mpr (le_of_lt hak)] at haR
  exact ⟨lL, tL, lR, tR, hvalidL, hvalidR, hl_sum_pw, ht_sum_pw, hcardL, hcardR⟩

lemma isGridCoupling_add {M : ℕ} {r l₁ t₁ l₂ t₂ : Fin M → ℝ}
    {C₁ C₂ : Matrix (Fin M) (Fin M) ℝ}
    (h₁ : IsGridCoupling r l₁ t₁ C₁) (h₂ : IsGridCoupling r l₂ t₂ C₂) :
    IsGridCoupling r (fun i => l₁ i + l₂ i) (fun i => t₁ i + t₂ i) (C₁ + C₂) where
  nonneg := fun m k => add_nonneg (h₁.nonneg m k) (h₂.nonneg m k)
  col_sum := fun k => by simp [Finset.sum_add_distrib, h₁.col_sum k, h₂.col_sum k]
  row_sum := fun m => by simp [Finset.sum_add_distrib, h₁.row_sum m, h₂.row_sum m]
  row_mom := fun m => by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, h₁.row_mom m, h₂.row_mom m]

/-- **Constructive Finite Two-Row Blackwell Coupling Theorem**:
    For any strictly increasing likelihood grid `r : Fin M → ℝ` and nonnegative weights `l, t`
    having equal total mass, equal first `r`-moment, and nonnegative call-option gaps `callGap r l t k ≥ 0`
    at all grid nodes `k`, there exists a nonnegative coupling matrix `C` transporting `l` to `t`
    while preserving `r`! -/
theorem exists_two_row_coupling {M : ℕ} {r : Fin M → ℝ} (hr : StrictMono r) :
    ∀ {l t : Fin M → ℝ}, ValidGridPair r l t →
      ∃ C : Matrix (Fin M) (Fin M) ℝ, IsGridCoupling r l t C := by
  suffices hmain : ∀ (n : ℕ) (l t : Fin M → ℝ),
      (disjSupp l t).card = n → ValidGridPair r l t →
      ∃ C : Matrix (Fin M) (Fin M) ℝ, IsGridCoupling r l t C by
    intro l t hvalid
    exact hmain (disjSupp l t).card l t rfl hvalid
  intro n
  refine Nat.strong_induction_on n fun n ih => by
    intro l t hcard hvalid
    -- Step 0: Strip `μ i = min (l i) (t i)` along the diagonal
    let μ : Fin M → ℝ := fun i => min (l i) (t i)
    let l₁ : Fin M → ℝ := fun i => l i - μ i
    let t₁ : Fin M → ℝ := fun i => t i - μ i
    have hdiff₁ : ∀ i, l₁ i - t₁ i = l i - t i := fun i => by dsimp [l₁, t₁]; ring
    have hdisj_eq : disjSupp l₁ t₁ = disjSupp l t := by
      ext i
      simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> intro heq <;> apply h
      · dsimp [l₁, t₁] at heq ⊢; linarith
      · linarith [hdiff₁ i]
    have hdisj₁ : ∀ i, l₁ i = 0 ∨ t₁ i = 0 := by
      intro i; dsimp [l₁, t₁, μ]
      rcases le_total (l i) (t i) with hle | hle
      · left; rw [min_eq_left hle, sub_self]
      · right; rw [min_eq_right hle, sub_self]
    have hvalid₁ : ValidGridPair r l₁ t₁ := {
      l_nonneg := fun i => sub_nonneg.mpr (min_le_left _ _)
      t_nonneg := fun i => sub_nonneg.mpr (min_le_right _ _)
      sum_eq := by
        have h : ∑ i, (l₁ i - t₁ i) = 0 := by
          simp_rw [hdiff₁, Finset.sum_sub_distrib, hvalid.sum_eq, sub_self]
        rwa [Finset.sum_sub_distrib, sub_eq_zero] at h
      mom_eq := by
        have h : ∑ i, (r i * l₁ i - r i * t₁ i) = 0 := by
          have h2 : ∀ i, r i * l₁ i - r i * t₁ i = r i * (l i - t i) := fun i => by
            rw [← mul_sub, hdiff₁]
          simp_rw [h2, mul_sub, Finset.sum_sub_distrib, hvalid.mom_eq, sub_self]
        rwa [Finset.sum_sub_distrib, sub_eq_zero] at h
      call_nonneg := fun k => by
        have h : callGap r l₁ t₁ k = callGap r l t k := by
          unfold callGap; simp_rw [hdiff₁]
        rw [h]; exact hvalid.call_nonneg k
    }
    have hCμ : IsGridCoupling r μ μ (Matrix.diagonal μ) := {
      nonneg := fun m k => by
        by_cases h : m = k
        · subst h; simp [μ, hvalid.l_nonneg m, hvalid.t_nonneg m]
        · simp [Matrix.diagonal_apply_ne _ h]
      col_sum := fun k => by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; exact Matrix.diagonal_apply_ne _ hmk
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      row_sum := fun m => by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; exact Matrix.diagonal_apply_ne _ (Ne.symm hkm)
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      row_mom := fun m => by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hk; simp [Matrix.diagonal_apply_ne _ (Ne.symm hk)]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    }
    suffices hsub₁ : ∃ C₁ : Matrix (Fin M) (Fin M) ℝ, IsGridCoupling r l₁ t₁ C₁ by
      rcases hsub₁ with ⟨C₁, hC₁⟩
      refine ⟨Matrix.diagonal μ + C₁, ?_⟩
      have hcomb := isGridCoupling_add hCμ hC₁
      have hl_rec : (fun i => μ i + l₁ i) = l := by ext i; dsimp [l₁]; ring
      have ht_rec : (fun i => μ i + t₁ i) = t := by ext i; dsimp [t₁]; ring
      rwa [hl_rec, ht_rec] at hcomb
    -- Now solve `(l₁, t₁)` with `disjSupp l₁ t₁` of size `n`
    let S := disjSupp l₁ t₁
    have hScard : S.card = n := by dsimp [S]; rw [hdisj_eq, hcard]
    by_cases hS : S.Nonempty
    · let a := S.min' hS
      let b := S.max' hS
      have ha_mem : a ∈ S := Finset.min'_mem S hS
      have hb_mem : b ∈ S := Finset.max'_mem S hS
      have ha_le : ∀ i ∈ S, a ≤ i := fun i hi => Finset.min'_le S i hi
      have hb_ge : ∀ i ∈ S, i ≤ b := fun i hi => Finset.le_max' S i hi
      have hzero_outside : ∀ i, i ∉ S → l₁ i = 0 ∧ t₁ i = 0 := by
        intro i hi
        simp only [S, disjSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rcases hdisj₁ i with h0 | h0
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, h0⟩
      have hab : a < b := by
        rcases lt_or_eq_of_le (ha_le b hb_mem) with hlt | heq
        · exact hlt
        · exfalso
          have hsum_single : ∑ i : Fin M, (l₁ i - t₁ i) = l₁ a - t₁ a := by
            refine Finset.sum_eq_single a (fun i _ hia => ?_) (fun hm => False.elim (hm (Finset.mem_univ _)))
            have hiS : i ∉ S := fun hi => hia (le_antisymm (heq ▸ hb_ge i hi) (ha_le i hi))
            rw [(hzero_outside i hiS).1, (hzero_outside i hiS).2, sub_self]
          have hz : ∑ i : Fin M, (l₁ i - t₁ i) = 0 := by
            rw [Finset.sum_sub_distrib, hvalid₁.sum_eq, sub_self]
          rw [hsum_single, sub_eq_zero] at hz
          simp only [S, disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
          exact ha_mem hz
      -- Check if there exists `k` with `a < k < b` and `callGap r l₁ t₁ k = 0`
      by_cases hex_zero : ∃ k : Fin M, a < k ∧ k < b ∧ callGap r l₁ t₁ k = 0
      · rcases hex_zero with ⟨k, hak, hkb, hgk⟩
        obtain ⟨lL, tL, lR, tR, hvL, hvR, hlLR, htLR, hcL, hcR⟩ :=
          split_at_zero_callGap hr hvalid₁ hdisj₁ ha_mem hb_mem hak hkb hgk
        rw [hScard] at hcL hcR
        obtain ⟨CL, hCL⟩ := ih (disjSupp lL tL).card hcL lL tL rfl hvL
        obtain ⟨CR, hCR⟩ := ih (disjSupp lR tR).card hcR lR tR rfl hvR
        refine ⟨CL + CR, ?_⟩
        have hcomb := isGridCoupling_add hCL hCR
        have hl_eq : (fun i => lL i + lR i) = l₁ := funext hlLR
        have ht_eq : (fun i => tL i + tR i) = t₁ := funext htLR
        rwa [hl_eq, ht_eq] at hcomb
      · -- All interior `k ∈ (a, b)` satisfy `0 < callGap r l₁ t₁ k`!
        have hgk_pos : ∀ k : Fin M, a < k → k < b → 0 < callGap r l₁ t₁ k := by
          intro k hak hkb
          rcases lt_or_eq_of_le (hvalid₁.call_nonneg k) with hpos | hzero
          · exact hpos
          · exact False.elim (hex_zero ⟨k, hak, hkb, hzero.symm⟩)
        -- Prove `l₁ a > 0, t₁ a = 0` and `l₁ b > 0, t₁ b = 0`
        have hb_lt : 0 < b.val := lt_of_le_of_lt (Nat.zero_le a.val) hab
        let b_prev : Fin M := ⟨b.val - 1, by have := b.isLt; omega⟩
        have hgb_prev : callGap r l₁ t₁ b_prev = (l₁ b - t₁ b) * (r b - r b_prev) := by
          rw [callGap_eq_sum_gt hr l₁ t₁ b_prev]
          refine Finset.sum_eq_single b (fun i hi hib => ?_) (fun hnot => ?_)
          · rw [Finset.mem_filter] at hi
            have hi_gt : b < i := by
              apply Fin.lt_def.mpr
              have h1 : b_prev.val < i.val := hi.2
              have h2 : i.val ≠ b.val := Fin.val_ne_of_ne hib
              dsimp [b_prev] at h1; omega
            have hiS : i ∉ S := fun hmem => not_le_of_gt hi_gt (hb_ge i hmem)
            rw [(hzero_outside i hiS).1, (hzero_outside i hiS).2, sub_self, zero_mul]
          · exfalso; apply hnot
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [b_prev]; omega)⟩
        have htb0 : t₁ b = 0 ∧ 0 < l₁ b := by
          have hnn := hvalid₁.call_nonneg b_prev
          rw [hgb_prev] at hnn
          have hrpos : 0 < r b - r b_prev :=
            sub_pos.mpr (hr (Fin.lt_def.mpr (by dsimp [b_prev]; omega)))
          have hle_bt : t₁ b ≤ l₁ b := by
            have := nonneg_of_mul_nonneg_left hnn hrpos; linarith
          have hb_ne : l₁ b ≠ t₁ b := by
            simpa [S, disjSupp] using hb_mem
          rcases hdisj₁ b with hlb0 | htb0
          · exfalso; apply hb_ne; linarith [hvalid₁.t_nonneg b]
          · exact ⟨htb0, lt_of_le_of_ne (hvalid₁.l_nonneg b) (fun h => hb_ne (h.symm.trans htb0.symm))⟩
        have hga_zero : callGap r l₁ t₁ a = 0 := by
          unfold callGap
          have hmax : ∀ i : Fin M, (l₁ i - t₁ i) * max 0 (r i - r a) = (l₁ i - t₁ i) * (r i - r a) := by
            intro i
            by_cases hiS : i ∈ S
            · rw [max_eq_right (sub_nonneg.mpr (hr.monotone (ha_le i hiS)))]
            · rw [(hzero_outside i hiS).1, (hzero_outside i hiS).2, sub_self, zero_mul, zero_mul]
          simp_rw [hmax]
          have hexp : ∑ i : Fin M, (l₁ i - t₁ i) * (r i - r a) =
              ((∑ i, r i * l₁ i) - (∑ i, r i * t₁ i)) - r a * ((∑ i, l₁ i) - (∑ i, t₁ i)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hexp, hvalid₁.mom_eq, hvalid₁.sum_eq, sub_self, sub_self, mul_zero, sub_self]
        let a_next : Fin M := ⟨a.val + 1, by have := b.isLt; have : a.val < b.val := hab; omega⟩
        have hta0 : t₁ a = 0 ∧ 0 < l₁ a := by
          have hsl := callGap_succ_sub hr l₁ t₁ (k₁ := a) (k₂ := a_next) rfl
          rw [hga_zero, sub_zero] at hsl
          have hSR_a : ∑ i ∈ Finset.univ.filter (fun i => a < i), (t₁ i - l₁ i) = l₁ a - t₁ a := by
            have htot : ∑ i : Fin M, (t₁ i - l₁ i) = 0 := by
              rw [Finset.sum_sub_distrib, hvalid₁.sum_eq, sub_self]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M => a < i)] at htot
            have hrest : ∑ i ∈ Finset.univ.filter (fun i => ¬ a < i), (t₁ i - l₁ i) = t₁ a - l₁ a := by
              refine Finset.sum_eq_single a (fun i hi hia => ?_) (fun hnot => ?_)
              · rw [Finset.mem_filter, not_lt] at hi
                have hi_lt : i < a := lt_of_le_of_ne hi.2 hia
                have hiS : i ∉ S := fun hmem => not_le_of_gt hi_lt (ha_le i hmem)
                rw [(hzero_outside i hiS).1, (hzero_outside i hiS).2, sub_self]
              · exfalso; apply hnot; simp
            linarith
          rw [hSR_a] at hsl
          have hnn := hvalid₁.call_nonneg a_next
          rw [hsl] at hnn
          have hrpos : 0 < r a_next - r a :=
            sub_pos.mpr (hr (Fin.lt_def.mpr (by dsimp [a_next]; omega)))
          have hle_at : t₁ a ≤ l₁ a := by
            have := nonneg_of_mul_nonneg_right hnn hrpos; linarith
          have ha_ne : l₁ a ≠ t₁ a := by simpa [S, disjSupp] using ha_mem
          rcases hdisj₁ a with hla0 | hta0
          · exfalso; apply ha_ne; linarith [hvalid₁.t_nonneg a]
          · exact ⟨hta0, lt_of_le_of_ne (hvalid₁.l_nonneg a) (fun h => ha_ne (h.symm.trans hta0.symm))⟩
        -- Find `m` with `a < m < b` and `0 < t₁ m`
        have hex_m : ∃ m : Fin M, a < m ∧ m < b ∧ 0 < t₁ m := by
          have hsum_t_pos : 0 < ∑ i : Fin M, t₁ i := by
            rw [← hvalid₁.sum_eq]
            exact lt_of_lt_of_le hta0.2 (Finset.single_le_sum (fun i _ => hvalid₁.l_nonneg i) (Finset.mem_univ a))
          by_contra hno
          push Not at hno
          have hsum_t_zero : ∑ i : Fin M, t₁ i = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hiS : i ∈ S
            · have hai : a ≤ i := ha_le i hiS
              have hib : i ≤ b := hb_ge i hiS
              rcases eq_or_lt_of_le hai with rfl | hai'
              · exact hta0.1
              · rcases eq_or_lt_of_le hib with rfl | hib'
                · exact htb0.1
                · exact le_antisymm (hno i hai' hib') (hvalid₁.t_nonneg i)
            · exact (hzero_outside i hiS).2
          linarith
        obtain ⟨m, ham, hmb, htm_pos⟩ := hex_m
        have hlm_zero : l₁ m = 0 := (hdisj₁ m).resolve_right (ne_of_gt htm_pos)
        -- Three-point barycentric cancellation `(a, m, b)`
        let α : ℝ := (r b - r m) / (r b - r a)
        let β : ℝ := (r m - r a) / (r b - r a)
        have hr_ba : 0 < r b - r a := sub_pos.mpr (hr hab)
        have hα_pos : 0 < α := div_pos (sub_pos.mpr (hr hmb)) hr_ba
        have hβ_pos : 0 < β := div_pos (sub_pos.mpr (hr ham)) hr_ba
        have hαβ_sum : α + β = 1 := by
          dsimp [α, β]; rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hr_ba)]
        have hαβ_mom : α * r a + β * r b = r m := by
          dsimp [α, β]; field_simp [ne_of_gt hr_ba]; ring
        let δ : Fin M → ℝ := fun k =>
          α * max 0 (r a - r k) + β * max 0 (r b - r k) - max 0 (r m - r k)
        have hδ_out : ∀ k : Fin M, (k ≤ a ∨ b ≤ k) → δ k = 0 := by
          intro k hout
          dsimp only [δ]
          rcases hout with hka | hbk
          · have hra : 0 ≤ r a - r k := sub_nonneg.mpr (hr.monotone hka)
            have hrb : 0 ≤ r b - r k := sub_nonneg.mpr (hr.monotone (le_trans hka (le_of_lt hab)))
            have hrm : 0 ≤ r m - r k := sub_nonneg.mpr (hr.monotone (le_trans hka (le_of_lt ham)))
            rw [max_eq_right hra, max_eq_right hrb, max_eq_right hrm]
            calc α * (r a - r k) + β * (r b - r k) - (r m - r k)
                = (α * r a + β * r b - r m) - (α + β - 1) * r k := by ring
              _ = 0 := by rw [hαβ_mom, hαβ_sum]; ring
          · have hra : r a - r k ≤ 0 := sub_nonpos.mpr (hr.monotone (le_trans (le_of_lt hab) hbk))
            have hrb : r b - r k ≤ 0 := sub_nonpos.mpr (hr.monotone hbk)
            have hrm : r m - r k ≤ 0 := sub_nonpos.mpr (hr.monotone (le_trans (le_of_lt hmb) hbk))
            rw [max_eq_left hra, max_eq_left hrb, max_eq_left hrm]; ring
        have hδ_in : ∀ k : Fin M, a < k → k < b → 0 < δ k := by
          intro k hak hkb
          dsimp only [δ]
          have hra : r a - r k ≤ 0 := sub_nonpos.mpr (hr.monotone (le_of_lt hak))
          have hrb : 0 ≤ r b - r k := sub_nonneg.mpr (hr.monotone (le_of_lt hkb))
          rw [max_eq_left hra, max_eq_right hrb, mul_zero, zero_add]
          by_cases hkm : k ≤ m
          · rw [max_eq_right (sub_nonneg.mpr (hr.monotone hkm))]
            have heq : β * (r b - r k) - (r m - r k) = α * (r k - r a) := by
              have h1 : r m = α * r a + β * r b := hαβ_mom.symm
              have h2 : 1 - β = α := by linarith [hαβ_sum]
              calc β * (r b - r k) - (r m - r k)
                  = β * r b - r m + (1 - β) * r k := by ring
                _ = α * (r k - r a) := by rw [h1, h2]; ring
            rw [heq]
            exact mul_pos hα_pos (sub_pos.mpr (hr hak))
          · have hmk : m < k := not_le.mp hkm
            rw [max_eq_left (sub_nonpos.mpr (hr.monotone (le_of_lt hmk))), sub_zero]
            exact mul_pos hβ_pos (sub_pos.mpr (hr hkb))
        let I_in : Finset (Fin M) := Finset.univ.filter (fun k => a < k ∧ k < b)
        let E : Finset ℝ :=
          insert (t₁ m) (insert (l₁ a / α) (insert (l₁ b / β)
            (I_in.image (fun k => callGap r l₁ t₁ k / δ k))))
        have hE_ne : E.Nonempty := ⟨t₁ m, Finset.mem_insert_self _ _⟩
        let ε : ℝ := E.min' hE_ne
        have hε_pos : 0 < ε := by
          have hmem : ε ∈ E := Finset.min'_mem E hE_ne
          simp only [E, Finset.mem_insert, Finset.mem_image, I_in, Finset.mem_filter,
            Finset.mem_univ, true_and] at hmem
          rcases hmem with h | h | h | ⟨k, ⟨hak, hkb⟩, h⟩
          · rw [h]; exact htm_pos
          · rw [h]; exact div_pos hta0.2 hα_pos
          · rw [h]; exact div_pos htb0.2 hβ_pos
          · rw [← h]; exact div_pos (hgk_pos k hak hkb) (hδ_in k hak hkb)
        have hε_le_tm : ε ≤ t₁ m := Finset.min'_le E _ (by simp [E])
        have hε_le_la : ε * α ≤ l₁ a := by
          have h : ε ≤ l₁ a / α := Finset.min'_le E _ (by simp [E])
          exact (le_div_iff₀ hα_pos).mp h
        have hε_le_lb : ε * β ≤ l₁ b := by
          have h : ε ≤ l₁ b / β := Finset.min'_le E _ (by simp [E])
          exact (le_div_iff₀ hβ_pos).mp h
        have hε_le_g : ∀ k : Fin M, ε * δ k ≤ callGap r l₁ t₁ k := by
          intro k
          by_cases hin : a < k ∧ k < b
          · have hmem : callGap r l₁ t₁ k / δ k ∈ E := by
              simp only [E, Finset.mem_insert, Finset.mem_image, I_in, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr (Or.inr (Or.inr ⟨k, hin, rfl⟩))
            exact (le_div_iff₀ (hδ_in k hin.1 hin.2)).mp (Finset.min'_le E _ hmem)
          · have hout : k ≤ a ∨ b ≤ k := by
              rw [not_and_or, not_lt, not_lt] at hin; exact hin
            rw [hδ_out k hout, mul_zero]
            exact hvalid₁.call_nonneg k
        let Δl : Fin M → ℝ := fun i => if i = a then ε * α else if i = b then ε * β else 0
        let Δt : Fin M → ℝ := fun i => if i = m then ε else 0
        let l₂ : Fin M → ℝ := fun i => l₁ i - Δl i
        let t₂ : Fin M → ℝ := fun i => t₁ i - Δt i
        let C_step : Matrix (Fin M) (Fin M) ℝ :=
          Matrix.of fun row col =>
            if row = m then (if col = a then ε * α else if col = b then ε * β else 0) else 0
        have hba_ne : b ≠ a := ne_of_gt hab
        have hC_step : IsGridCoupling r Δl Δt C_step := {
          nonneg := fun row col => by
            dsimp only [C_step, Matrix.of_apply]
            split_ifs
            · exact mul_nonneg (le_of_lt hε_pos) (le_of_lt hα_pos)
            · exact mul_nonneg (le_of_lt hε_pos) (le_of_lt hβ_pos)
            · exact le_rfl
            · exact le_rfl
          col_sum := fun col => by
            rw [Finset.sum_eq_single m]
            · simp [C_step, Δl]
            · intro row _ hrm; simp [C_step, hrm]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          row_sum := fun row => by
            by_cases hrm : row = m
            · subst hrm
              dsimp only [C_step, Δt, Matrix.of_apply]
              simp only [↓reduceIte]
              have hsum_ab : ∑ col : Fin M, (if col = a then ε * α else if col = b then ε * β else 0) =
                  ε * α + ε * β := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_true rfl]
                congr 1
                rw [Finset.sum_eq_single b]
                · simp [hba_ne]
                · intro c hc hcb
                  have hca : c ≠ a := Finset.ne_of_mem_erase hc
                  simp [hca, hcb]
                · intro hb_not
                  exact False.elim (hb_not (Finset.mem_erase.mpr ⟨hba_ne, Finset.mem_univ b⟩))
              rw [hsum_ab, ← mul_add, hαβ_sum, mul_one]
            · dsimp only [C_step, Δt, Matrix.of_apply]
              simp [hrm]
          row_mom := fun row => by
            by_cases hrm : row = m
            · subst hrm
              dsimp only [C_step, Δt, Matrix.of_apply]
              simp only [↓reduceIte]
              have hsum_ab : ∑ col : Fin M,
                  r col * (if col = a then ε * α else if col = b then ε * β else 0) =
                  r a * (ε * α) + r b * (ε * β) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_true rfl]
                congr 1
                rw [Finset.sum_eq_single b]
                · simp [hba_ne]
                · intro c hc hcb
                  have hca : c ≠ a := Finset.ne_of_mem_erase hc
                  simp [hca, hcb]
                · intro hb_not
                  exact False.elim (hb_not (Finset.mem_erase.mpr ⟨hba_ne, Finset.mem_univ b⟩))
              rw [hsum_ab]
              calc r a * (ε * α) + r b * (ε * β)
                  = (α * r a + β * r b) * ε := by ring
                _ = r row * ε := by rw [hαβ_mom]
            · dsimp only [C_step, Δt, Matrix.of_apply]
              simp [hrm]
        }
        have hcall₂ : ∀ k : Fin M, callGap r l₂ t₂ k = callGap r l₁ t₁ k - ε * δ k := by
          intro k
          have hΔ_gap : ∑ i : Fin M, (Δl i - Δt i) * max 0 (r i - r k) = ε * δ k := by
            have hsum1 : ∑ i : Fin M, Δl i * max 0 (r i - r k) =
                (ε * α) * max 0 (r a - r k) + (ε * β) * max 0 (r b - r k) := by
              dsimp only [Δl]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_true rfl]
              congr 1
              rw [Finset.sum_eq_single b]
              · simp [hba_ne]
              · intro c hc hcb
                have hca : c ≠ a := Finset.ne_of_mem_erase hc
                simp [hca, hcb]
              · intro hb_not
                exact False.elim (hb_not (Finset.mem_erase.mpr ⟨hba_ne, Finset.mem_univ b⟩))
            have hsum2 : ∑ i : Fin M, Δt i * max 0 (r i - r k) = ε * max 0 (r m - r k) := by
              dsimp only [Δt]
              rw [Finset.sum_eq_single m]
              · simp
              · intro c _ hcm; simp [hcm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            simp_rw [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2]
            dsimp only [δ]; ring
          unfold callGap
          rw [← hΔ_gap, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp [l₂, t₂]; ring
        have hvalid₂ : ValidGridPair r l₂ t₂ := {
          l_nonneg := fun i => by
            dsimp only [l₂, Δl]
            by_cases hia : i = a
            · subst hia; simp [hε_le_la]
            · by_cases hib : i = b
              · subst hib; simp [hia, hε_le_lb]
              · simp [hia, hib, hvalid₁.l_nonneg i]
          t_nonneg := fun i => by
            dsimp only [t₂, Δt]
            by_cases him : i = m
            · subst him; simp [hε_le_tm]
            · simp [him, hvalid₁.t_nonneg i]
          sum_eq := by
            have hΔl_sum : ∑ i, Δl i = ε := by
              have hc := fun k => hC_step.col_sum k
              simp_rw [← hc]
              rw [Finset.sum_comm]
              simp_rw [hC_step.row_sum]
              dsimp only [Δt]
              rw [Finset.sum_eq_single m]
              · simp
              · intro c _ hcm; simp [hcm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            have hΔt_sum : ∑ i, Δt i = ε := by
              dsimp only [Δt]
              rw [Finset.sum_eq_single m]
              · simp
              · intro c _ hcm; simp [hcm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            dsimp only [l₂, t₂]
            simp_rw [Finset.sum_sub_distrib, hvalid₁.sum_eq, hΔl_sum, hΔt_sum]
          mom_eq := by
            have hΔl_mom : ∑ i, r i * Δl i = r m * ε := by
              have hc := fun k => hC_step.col_sum k
              have hrw : ∀ i, r i * Δl i = ∑ row, r i * C_step row i := fun i => by
                rw [← Finset.mul_sum, hc]
              simp_rw [hrw]
              rw [Finset.sum_comm]
              simp_rw [hC_step.row_mom]
              dsimp only [Δt]
              rw [Finset.sum_eq_single m]
              · simp
              · intro c _ hcm; simp [hcm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            have hΔt_mom : ∑ i, r i * Δt i = r m * ε := by
              dsimp only [Δt]
              rw [Finset.sum_eq_single m]
              · simp
              · intro c _ hcm; simp [hcm]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            dsimp only [l₂, t₂]
            simp_rw [mul_sub, Finset.sum_sub_distrib, hvalid₁.mom_eq, hΔl_mom, hΔt_mom]
          call_nonneg := fun k => by
            rw [hcall₂ k]; linarith [hε_le_g k]
        }
        have hdisj₂ : ∀ i, l₂ i = 0 ∨ t₂ i = 0 := by
          intro i
          have hl2_le : l₂ i ≤ l₁ i := by
            dsimp only [l₂, Δl]; split_ifs
            · linarith [mul_pos hε_pos hα_pos]
            · linarith [mul_pos hε_pos hβ_pos]
            · linarith
          have ht2_le : t₂ i ≤ t₁ i := by
            dsimp only [t₂, Δt]; split_ifs <;> linarith
          rcases hdisj₁ i with h0 | h0
          · left; exact le_antisymm (hl2_le.trans (le_of_eq h0)) (hvalid₂.l_nonneg i)
          · right; exact le_antisymm (ht2_le.trans (le_of_eq h0)) (hvalid₂.t_nonneg i)
        have hsub_supp : disjSupp l₂ t₂ ⊆ S := by
          intro i hi
          by_contra hiS
          have hz := hzero_outside i hiS
          have hl2_0 : l₂ i = 0 := by
            have hle : l₂ i ≤ l₁ i := by
              dsimp only [l₂, Δl]; split_ifs
              · linarith [mul_pos hε_pos hα_pos]
              · linarith [mul_pos hε_pos hβ_pos]
              · linarith
            exact le_antisymm (hle.trans (le_of_eq hz.1)) (hvalid₂.l_nonneg i)
          have ht2_0 : t₂ i = 0 := by
            have hle : t₂ i ≤ t₁ i := by
              dsimp only [t₂, Δt]; split_ifs <;> linarith
            exact le_antisymm (hle.trans (le_of_eq hz.2)) (hvalid₂.t_nonneg i)
          simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi (hl2_0.trans ht2_0.symm)
        suffices hsub₂ : ∃ C₂ : Matrix (Fin M) (Fin M) ℝ, IsGridCoupling r l₂ t₂ C₂ by
          rcases hsub₂ with ⟨C₂, hC₂⟩
          refine ⟨C_step + C₂, ?_⟩
          have hcomb := isGridCoupling_add hC_step hC₂
          have hl_rec : (fun i => Δl i + l₂ i) = l₁ := by ext i; dsimp [l₂]; ring
          have ht_rec : (fun i => Δt i + t₂ i) = t₁ := by ext i; dsimp [t₂]; ring
          rwa [hl_rec, ht_rec] at hcomb
        rcases lt_or_eq_of_le (Finset.card_le_card hsub_supp) with hlt_card | heq_card
        · rw [hScard] at hlt_card
          exact ih (disjSupp l₂ t₂).card hlt_card l₂ t₂ rfl hvalid₂
        · have heq_supp : disjSupp l₂ t₂ = S := Finset.eq_of_subset_of_card_le hsub_supp (le_of_eq heq_card.symm)
          -- Examine which candidate achieved `ε = E.min'`
          have hmemE : ε ∈ E := Finset.min'_mem E hE_ne
          simp only [E, Finset.mem_insert, Finset.mem_image, I_in, Finset.mem_filter,
            Finset.mem_univ, true_and] at hmemE
          rcases hmemE with h_tm | h_la | h_lb | ⟨k₀, ⟨hak₀, hk₀b⟩, h_gk₀⟩
          · -- Contradiction: `m ∈ S`, yet `l₂ m = 0 = t₂ m`
            exfalso
            have hmS : m ∈ S := by
              simp only [S, disjSupp, Finset.mem_filter, Finset.mem_univ, true_and, hlm_zero]
              exact ne_of_lt htm_pos
            rw [← heq_supp] at hmS
            simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
            have hl2m : l₂ m = 0 := by
              dsimp only [l₂, Δl]
              rw [ite_false (ne_of_gt ham), ite_false (ne_of_lt hmb), hlm_zero, sub_zero]
            have ht2m : t₂ m = 0 := by dsimp only [t₂, Δt]; simp [h_tm]
            exact hmS (hl2m.trans ht2m.symm)
          · exfalso
            have ha2 : a ∈ disjSupp l₂ t₂ := heq_supp.symm ▸ ha_mem
            simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha2
            have hl2a : l₂ a = 0 := by
              dsimp only [l₂, Δl]; rw [ite_true rfl, h_la, div_mul_cancel₀ _ (ne_of_gt hα_pos), sub_self]
            have ht2a : t₂ a = 0 := by
              dsimp only [t₂, Δt]; rw [ite_false (ne_of_lt ham), hta0.1, sub_zero]
            exact ha2 (hl2a.trans ht2a.symm)
          · exfalso
            have hb2 : b ∈ disjSupp l₂ t₂ := heq_supp.symm ▸ hb_mem
            simp only [disjSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hb2
            have hl2b : l₂ b = 0 := by
              dsimp only [l₂, Δl]
              rw [ite_false hba_ne, ite_true rfl, h_lb, div_mul_cancel₀ _ (ne_of_gt hβ_pos), sub_self]
            have ht2b : t₂ b = 0 := by
              dsimp only [t₂, Δt]; rw [ite_false (ne_of_gt hmb), htb0.1, sub_zero]
            exact hb2 (hl2b.trans ht2b.symm)
          · -- `callGap r l₂ t₂ k₀ = 0` with `a < k₀ < b`: split immediately!
            have hgk₀_zero : callGap r l₂ t₂ k₀ = 0 := by
              rw [hcall₂ k₀, ← h_gk₀, div_mul_cancel₀ _ (ne_of_gt (hδ_in k₀ hak₀ hk₀b)), sub_self]
            have ha_mem₂ : a ∈ disjSupp l₂ t₂ := heq_supp.symm ▸ ha_mem
            have hb_mem₂ : b ∈ disjSupp l₂ t₂ := heq_supp.symm ▸ hb_mem
            obtain ⟨lL, tL, lR, tR, hvL, hvR, hlLR, htLR, hcL, hcR⟩ :=
              split_at_zero_callGap hr hvalid₂ hdisj₂ ha_mem₂ hb_mem₂ hak₀ hk₀b hgk₀_zero
            rw [heq_supp, hScard] at hcL hcR
            obtain ⟨CL, hCL⟩ := ih (disjSupp lL tL).card hcL lL tL rfl hvL
            obtain ⟨CR, hCR⟩ := ih (disjSupp lR tR).card hcR lR tR rfl hvR
            refine ⟨CL + CR, ?_⟩
            have hcomb := isGridCoupling_add hCL hCR
            have hl_eq : (fun i => lL i + lR i) = l₂ := funext hlLR
            have ht_eq : (fun i => tL i + tR i) = t₂ := funext htLR
            rwa [hl_eq, ht_eq] at hcomb
    · -- `S` is empty, so `l₁ = t₁ = 0`!
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hzero : ∀ i : Fin M, l₁ i = 0 ∧ t₁ i = 0 := by
        intro i
        have hi : i ∉ S := by rw [hS]; simp
        simp only [S, disjSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rcases hdisj₁ i with h0 | h0
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, h0⟩
      refine ⟨0, ?_⟩
      exact {
        nonneg := fun _ _ => le_rfl
        col_sum := fun k => by simp [(hzero k).1]
        row_sum := fun m => by simp [(hzero m).2]
        row_mom := fun m => by simp [(hzero m).2]
      }

/-! ## 4. 7-State Classical Grid Experiments `expA7`, `expB7` & All-Block CPTP Synthesis -/

/-- Classical 7-state diagonal experiment `expA7` corresponding to `A(z) = U(z)^3` on `j ∈ {-3..3}`. -/
def expA7 : Experiment 2 7 := fun i =>
  match i with
  | ⟨0, _⟩ => Matrix.diagonal (fun j : Fin 7 =>
      ((((4 : ℝ) ^ j.val / 64) * tildeA.coeff j.val : ℝ) : ℂ))
  | ⟨1, _⟩ => Matrix.diagonal (fun j : Fin 7 => ((tildeA.coeff j.val : ℝ) : ℂ))

/-- Classical 7-state diagonal experiment `expB7` corresponding to `B(z) = U(z)(U(z)^2 - ε H(z))`. -/
def expB7 : Experiment 2 7 := fun i =>
  match i with
  | ⟨0, _⟩ => Matrix.diagonal (fun j : Fin 7 =>
      ((((4 : ℝ) ^ j.val / 64) * tildeB.coeff j.val : ℝ) : ℂ))
  | ⟨1, _⟩ => Matrix.diagonal (fun j : Fin 7 => ((tildeB.coeff j.val : ℝ) : ℂ))

lemma eval_tildeU_one : tildeU.eval 1 = 1 := by
  unfold tildeU; simp; norm_num

lemma eval_tildeU_four : tildeU.eval 4 = 4 := by
  unfold tildeU; simp; norm_num

lemma eval_Q_poly_one : Q_poly.eval 1 = 0 := by
  unfold Q_poly; simp

lemma eval_Q_poly_four : Q_poly.eval 4 = 0 := by
  unfold Q_poly; simp

lemma eval_tildeA_one : tildeA.eval 1 = 1 := by
  unfold tildeA; simp [eval_tildeU_one]

lemma eval_tildeA_four : tildeA.eval 4 = 64 := by
  unfold tildeA; simp [eval_tildeU_four]; norm_num

lemma eval_tildeB_one : tildeB.eval 1 = 1 := by
  unfold tildeB tildeH; simp [eval_tildeU_one, eval_Q_poly_one]

lemma eval_tildeB_four : tildeB.eval 4 = 64 := by
  unfold tildeB tildeH; simp [eval_tildeU_four, eval_Q_poly_four]; norm_num

lemma natDegree_tildeU_le : tildeU.natDegree ≤ 2 := by
  rw [tildeU_expand]; compute_degree!

lemma natDegree_tildeA_le : tildeA.natDegree ≤ 6 := by
  unfold tildeA
  calc (tildeU ^ 3).natDegree ≤ 3 * tildeU.natDegree := Polynomial.natDegree_pow_le
    _ ≤ 3 * 2 := Nat.mul_le_mul_left 3 natDegree_tildeU_le
    _ = 6 := rfl

lemma natDegree_tildeH_le : tildeH.natDegree ≤ 4 := by
  rw [tildeH_expand]; compute_degree!

lemma natDegree_tildeB_le : tildeB.natDegree ≤ 6 := by
  unfold tildeB
  have hd2 : (tildeU ^ 2 - C eps14 * tildeH).natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · calc (tildeU ^ 2).natDegree ≤ 2 * tildeU.natDegree := Polynomial.natDegree_pow_le
        _ ≤ 4 := by linarith [natDegree_tildeU_le]
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) natDegree_tildeH_le
  exact le_trans (Polynomial.natDegree_mul_le) (by linarith [natDegree_tildeU_le, hd2])

/-- Sum of `Fin d` indices across a `k`-fold tensor power `Fin (d ^ k)`. -/
def finPowSum (d : ℕ) : ∀ (k : ℕ), Fin (d ^ k) → ℕ
  | 0, _ => 0
  | k + 1, p =>
      let q := finProdFinEquiv.symm p
      finPowSum d k q.1 + q.2.val

lemma finPowSum_le_six_mul (k : ℕ) : ∀ p : Fin (7 ^ k), finPowSum 7 k p ≤ 6 * k := by
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
      intro p
      dsimp only [finPowSum]
      have h1 := ih (finProdFinEquiv.symm p).1
      have h2 : (finProdFinEquiv.symm p).2.val ≤ 6 := by
        have := (finProdFinEquiv.symm p).2.isLt; omega
      omega

/-- Grid index `Fin (6 * k + 1)` of a tensor basis element `p : Fin (7 ^ k)`. -/
def gridIdx (k : ℕ) (p : Fin (7 ^ k)) : Fin (6 * k + 1) :=
  ⟨finPowSum 7 k p, Nat.lt_succ_of_le (finPowSum_le_six_mul k p)⟩

/-- Product of 1-copy real diagonal weights across `Fin (7 ^ k)`. -/
def prodWeight (w : Fin 7 → ℝ) : ∀ (k : ℕ), Fin (7 ^ k) → ℝ
  | 0, _ => 1
  | k + 1, p =>
      let q := finProdFinEquiv.symm p
      prodWeight w k q.1 * w q.2

lemma prodWeight_nonneg {w : Fin 7 → ℝ} (hw : ∀ j, 0 ≤ w j) (k : ℕ) :
    ∀ p : Fin (7 ^ k), 0 ≤ prodWeight w k p := by
  induction k with
  | zero => intro _; exact zero_le_one
  | succ k ih => intro p; exact mul_nonneg (ih _) (hw _)

lemma matTensorPow_diagonal_ofReal (w : Fin 7 → ℝ) :
    ∀ (k : ℕ), matTensorPow (Matrix.diagonal (fun j : Fin 7 => ((w j : ℝ) : ℂ))) k =
      Matrix.diagonal (fun p : Fin (7 ^ k) => ((prodWeight w k p : ℝ) : ℂ))
  | 0 => by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ))
      ext p q
      fin_cases p; fin_cases q
      simp
  | k + 1 => by
      change matTensorPow (Matrix.diagonal (fun j : Fin 7 => ((w j : ℝ) : ℂ))) k ⊗ₘ
          Matrix.diagonal (fun j : Fin 7 => ((w j : ℝ) : ℂ)) =
        Matrix.diagonal (fun p : Fin (7 ^ k * 7) => ((prodWeight w (k + 1) p : ℝ) : ℂ))
      rw [matTensorPow_diagonal_ofReal w k]
      ext p q
      rw [matTensor_apply]
      by_cases hpq : p = q
      · subst hpq
        simp [prodWeight]
      · rw [Matrix.diagonal_apply_ne _ hpq]
        have hne : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
            (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
          by_contra h
          push Not at h
          apply hpq
          exact finProdFinEquiv.symm.injective (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]
        · rw [Matrix.diagonal_apply_ne _ h2, mul_zero]

lemma prodWeight_likelihood_scale (w : Fin 7 → ℝ) (k : ℕ) :
    ∀ p : Fin (7 ^ k),
      prodWeight (fun j : Fin 7 => ((4 : ℝ) ^ j.val / 64) * w j) k p =
        ((4 : ℝ) ^ (finPowSum 7 k p) / (64 : ℝ) ^ k) * prodWeight w k p := by
  induction k with
  | zero => intro _; simp [prodWeight, finPowSum]
  | succ k ih =>
      intro p
      dsimp only [prodWeight, finPowSum]
      rw [ih (finProdFinEquiv.symm p).1, pow_add, pow_succ]
      ring

lemma sum_prodWeight_eq_pow_coeff {P : ℝ[X]} (hdeg : P.natDegree ≤ 6) (k : ℕ) :
    ∀ m : ℕ,
      (∑ p ∈ Finset.univ.filter (fun p : Fin (7 ^ k) => finPowSum 7 k p = m),
        prodWeight (fun j : Fin 7 => P.coeff j.val) k p) = (P ^ k).coeff m := by
  induction k with
  | zero =>
      intro m
      by_cases hm : m = 0
      · subst hm
        have hfilt : Finset.univ.filter (fun p : Fin (7 ^ 0) => finPowSum 7 0 p = 0) = Finset.univ := by
          ext p; simp [finPowSum]
        have hr0 : (P ^ 0).coeff 0 = 1 := by rw [pow_zero, coeff_one, ite_true rfl]
        rw [hfilt, hr0]
        change (∑ _p : Fin 1, (1 : ℝ)) = 1
        simp
      · have hfilt : Finset.univ.filter (fun p : Fin (7 ^ 0) => finPowSum 7 0 p = m) = ∅ := by
          ext p; simp [finPowSum, Ne.symm hm]
        rw [hfilt, Finset.sum_empty, pow_zero, coeff_one, ite_false hm]
  | succ k ih =>
      intro m
      have hlhs : (∑ p ∈ Finset.univ.filter (fun p : Fin (7 ^ (k + 1)) => finPowSum 7 (k + 1) p = m),
          prodWeight (fun j : Fin 7 => P.coeff j.val) (k + 1) p) =
          ∑ j : Fin 7,
            (∑ q ∈ Finset.univ.filter (fun q : Fin (7 ^ k) => finPowSum 7 k q + j.val = m),
              prodWeight (fun j : Fin 7 => P.coeff j.val) k q) * P.coeff j.val := by
        rw [Finset.sum_filter]
        change (∑ p : Fin (7 ^ k * 7),
            if finPowSum 7 k (finProdFinEquiv.symm p).1 + (finProdFinEquiv.symm p).2.val = m
            then prodWeight (fun j : Fin 7 => P.coeff j.val) k (finProdFinEquiv.symm p).1 *
              P.coeff (finProdFinEquiv.symm p).2.val
            else 0) = _
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      rw [hlhs, pow_succ, mul_comm (P ^ k) P, coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a => P.coeff b * (P ^ k).coeff a) m]
      have hrhs : ∑ b ∈ Finset.range (m + 1), P.coeff b * (P ^ k).coeff (m - b) =
          ∑ j : Fin 7, (if j.val ≤ m then (P ^ k).coeff (m - j.val) else 0) * P.coeff j.val := by
        have h1 : ∑ b ∈ Finset.range (m + 1), P.coeff b * (P ^ k).coeff (m - b) =
            ∑ b ∈ Finset.range 7, (if b ≤ m then (P ^ k).coeff (m - b) else 0) * P.coeff b := by
          let N := max (m + 1) 7
          have ha : ∑ b ∈ Finset.range (m + 1), P.coeff b * (P ^ k).coeff (m - b) =
              ∑ b ∈ Finset.range N, (if b ≤ m then (P ^ k).coeff (m - b) else 0) * P.coeff b := by
            rw [← Finset.sum_subset (Finset.range_mono (le_max_left (m + 1) 7))]
            · refine Finset.sum_congr rfl fun b hb => ?_
              rw [Finset.mem_range] at hb
              rw [ite_true (by omega), mul_comm]
            · intro b _ hnot
              rw [Finset.mem_range, not_lt] at hnot
              rw [ite_false (by omega), zero_mul]
          have hb : ∑ b ∈ Finset.range 7, (if b ≤ m then (P ^ k).coeff (m - b) else 0) * P.coeff b =
              ∑ b ∈ Finset.range N, (if b ≤ m then (P ^ k).coeff (m - b) else 0) * P.coeff b := by
            refine Finset.sum_subset (Finset.range_mono (le_max_right (m + 1) 7)) fun b _ hnot => ?_
            rw [Finset.mem_range, not_lt] at hnot
            have hPb : P.coeff b = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hPb, mul_zero]
          exact ha.trans hb.symm
        rw [h1, Fin.sum_univ_eq_sum_range (fun b => (if b ≤ m then (P ^ k).coeff (m - b) else 0) * P.coeff b) 7]
      rw [hrhs]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      by_cases hjm : j.val ≤ m
      · rw [ite_true hjm, ← ih (m - j.val)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [ite_false hjm]
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [Finset.mem_filter] at hq
        omega

/-- Call-option gap of a shifted quadratic atom `X^j * Q_poly` on `{0, ..., M - 1}` is nonnegative
    whenever `j + 2 < M`! -/
lemma callGap_X_pow_mul_Q_nonneg {M : ℕ} {j : ℕ} (hj : j + 2 < M) (k : Fin M) :
    0 ≤ ∑ s : Fin M, ((X ^ j * Q_poly).coeff s.val) * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) := by
  have hexp : X ^ j * Q_poly = X ^ (j + 2) - C (5 : ℝ) * X ^ (j + 1) + C (4 : ℝ) * X ^ j := by
    rw [Q_poly_expand, pow_add, pow_two]; ring
  rw [hexp]
  let s0 : Fin M := ⟨j, by omega⟩
  let s1 : Fin M := ⟨j + 1, by omega⟩
  let s2 : Fin M := ⟨j + 2, hj⟩
  have hterm : ∀ (d : ℕ) (hd : d < M),
      ∑ s : Fin M, ((X : ℝ[X]) ^ d).coeff s.val * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) =
        max 0 ((4 : ℝ) ^ d - (4 : ℝ) ^ k.val) := by
    intro d hd
    rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin M)]
    · simp [coeff_X_pow]
    · intro s _ hs
      have hne : s.val ≠ d := fun h => hs (Fin.ext h)
      rw [coeff_X_pow, ite_false hne, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hsum : ∑ s : Fin M,
      ((X ^ (j + 2) - C (5 : ℝ) * X ^ (j + 1) + C (4 : ℝ) * X ^ j).coeff s.val) *
        max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) =
      max 0 ((4 : ℝ) ^ (j + 2) - (4 : ℝ) ^ k.val) -
      5 * max 0 ((4 : ℝ) ^ (j + 1) - (4 : ℝ) ^ k.val) +
      4 * max 0 ((4 : ℝ) ^ j - (4 : ℝ) ^ k.val) := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hmul5 : ∑ s : Fin M, 5 * (X ^ (j + 1)).coeff s.val * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) =
        5 * ∑ s : Fin M, (X ^ (j + 1)).coeff s.val * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    have hmul4 : ∑ s : Fin M, 4 * (X ^ j).coeff s.val * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) =
        4 * ∑ s : Fin M, (X ^ j).coeff s.val * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [hmul5, hmul4, hterm (j + 2) hj, hterm (j + 1) (by omega), hterm j (by omega)]
  rw [hsum]
  have h4j_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  by_cases hkj : k.val ≤ j
  · have h0 : (4 : ℝ) ^ k.val ≤ (4 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) hkj
    have h1 : (4 : ℝ) ^ k.val ≤ (4 : ℝ) ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (4 : ℝ) ^ k.val ≤ (4 : ℝ) ^ (j + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr h1),
      max_eq_right (sub_nonneg.mpr h0)]
    simp only [pow_add]; norm_num; linarith
  · by_cases hkj1 : k.val = j + 1
    · rw [hkj1, max_eq_right (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (by omega))),
        max_eq_left (by linarith),
        max_eq_left (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))]
      simp only [pow_add]; norm_num
    · have hk_ge : j + 2 ≤ k.val := by omega
      rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) hk_ge)),
        max_eq_left (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) (by omega))),
        max_eq_left (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))]
      norm_num

/-- **All-Block Diagonal CPTP Synthesis (`expA7^{⊗ n} → expB7^{⊗ (n - 1)}`)**:
    For every `n ≥ 2`, there exists a single common physical `CPTPMap` converting both rows of
    `expA7^{⊗ n}` into `expB7^{⊗ (n - 1)}`! -/
theorem exactConvertible_expA7_pow_pred {n : ℕ} (hn : 2 ≤ n) :
    ExactConvertible (expTensorPow expA7 n) (expTensorPow expB7 (n - 1)) := by
  let M : ℕ := 6 * n + 1
  let r : Fin M → ℝ := fun s => (4 : ℝ) ^ s.val / (64 : ℝ) ^ n
  let l : Fin M → ℝ := fun s => (tildeA ^ n).coeff s.val
  let t : Fin M → ℝ := fun s => (X ^ 3 * tildeB ^ (n - 1)).coeff s.val
  have hr_mono : StrictMono r := by
    intro s₁ s₂ hlt
    dsimp only [r]
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hlt) (by positivity)
  have hl_deg : (tildeA ^ n).natDegree ≤ 6 * n := by
    calc (tildeA ^ n).natDegree ≤ n * tildeA.natDegree := Polynomial.natDegree_pow_le
      _ ≤ n * 6 := Nat.mul_le_mul_left n natDegree_tildeA_le
      _ = 6 * n := Nat.mul_comm n 6
  have ht_deg : (X ^ 3 * tildeB ^ (n - 1)).natDegree ≤ 6 * n := by
    calc (X ^ 3 * tildeB ^ (n - 1)).natDegree
        ≤ ((X : ℝ[X]) ^ 3).natDegree + (tildeB ^ (n - 1)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 3 + (n - 1) * tildeB.natDegree := by
          rw [Polynomial.natDegree_X_pow]
          exact Nat.add_le_add_left Polynomial.natDegree_pow_le 3
      _ ≤ 3 + (n - 1) * 6 := Nat.add_le_add_left (Nat.mul_le_mul_left _ natDegree_tildeB_le) 3
      _ ≤ 6 * n := by omega
  have hpoly_eval : ∀ (P : ℝ[X]), P.natDegree ≤ 6 * n → ∀ x : ℝ,
      ∑ s : Fin M, x ^ s.val * P.coeff s.val = P.eval x := by
    intro P hP x
    rw [Fin.sum_univ_eq_sum_range (fun m => x ^ m * P.coeff m) M,
      eval_eq_sum_range' (by dsimp [M]; omega : P.natDegree < M)]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hvalid : ValidGridPair r l t := by
    refine {
      l_nonneg := fun s => (polyNonneg_tildeA.pow n) s.val
      t_nonneg := fun s => ((polyNonneg_X.pow 3).mul (polyNonneg_tildeB.pow (n - 1))) s.val
      sum_eq := ?_
      mom_eq := ?_
      call_nonneg := ?_
    }
    · have h1 := hpoly_eval (tildeA ^ n) hl_deg 1
      have h2 := hpoly_eval (X ^ 3 * tildeB ^ (n - 1)) ht_deg 1
      simp only [one_pow, one_mul] at h1 h2
      dsimp only [l, t]
      rw [h1, h2, eval_pow, eval_tildeA_one, one_pow, eval_mul, eval_pow, eval_X,
        eval_pow, eval_tildeB_one]
      simp
    · have h1 := hpoly_eval (tildeA ^ n) hl_deg 4
      have h2 := hpoly_eval (X ^ 3 * tildeB ^ (n - 1)) ht_deg 4
      dsimp only [r, l, t]
      have hdiv1 : ∑ s : Fin M, ((4 : ℝ) ^ s.val / (64 : ℝ) ^ n) * (tildeA ^ n).coeff s.val =
          (∑ s : Fin M, (4 : ℝ) ^ s.val * (tildeA ^ n).coeff s.val) / (64 : ℝ) ^ n := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => div_mul_eq_mul_div _ _ _
      have hdiv2 : ∑ s : Fin M, ((4 : ℝ) ^ s.val / (64 : ℝ) ^ n) *
          (X ^ 3 * tildeB ^ (n - 1)).coeff s.val =
          (∑ s : Fin M, (4 : ℝ) ^ s.val * (X ^ 3 * tildeB ^ (n - 1)).coeff s.val) / (64 : ℝ) ^ n := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => div_mul_eq_mul_div _ _ _
      rw [hdiv1, hdiv2, h1, h2, eval_pow, eval_tildeA_four, eval_mul, eval_pow, eval_X,
        eval_pow, eval_tildeB_four]
      congr 1
      have h64 : (4 : ℝ) ^ 3 = 64 := by norm_num
      rw [h64, ← pow_succ', show n - 1 + 1 = n by omega]
    · intro k
      obtain ⟨R, hR_nn, hQR⟩ := exists_nonneg_quotient_poly hn
      -- Express `(Q_poly * R).coeff s.val` as `∑ j ∈ range (6 * n - 1), R.coeff j * (X^j * Q_poly).coeff s.val`
      have hR_coeff_hi : ∀ j : ℕ, 6 * n - 1 ≤ j → R.coeff j = 0 := by
        intro j hj
        by_contra hne
        have hpos : 0 < R.coeff j := lt_of_le_of_ne (hR_nn j) (Ne.symm hne)
        -- Look at highest nonzero coeff of `R`, or simpler: `natDegree Q_poly = 2`!
        have hQ_ne : Q_poly ≠ 0 := by
          intro h0
          have := congrArg (fun P => P.coeff 0) h0
          rw [Q_poly_expand] at this
          simp [coeff_X_pow, coeff_X, coeff_C] at this
        have hQ_deg : Q_poly.natDegree = 2 := by
          rw [Q_poly_expand]; compute_degree!
        have hR_ne : R ≠ 0 := fun h0 => by simp [h0] at hne
        have hdeg_QR : (Q_poly * R).natDegree = 2 + R.natDegree := by
          rw [Polynomial.natDegree_mul hQ_ne hR_ne, hQ_deg]
        have hQR_le : (Q_poly * R).natDegree ≤ 6 * n := by
          rw [← hQR]
          exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hl_deg ht_deg)
        have hR_deg_le : R.natDegree ≤ 6 * n - 2 := by omega
        exact hne (coeff_eq_zero_of_natDegree_lt (by omega))
      have hR_eq_sum : R = ∑ j ∈ Finset.range (6 * n - 1), C (R.coeff j) * X ^ j := by
        ext m
        rw [coeff_finset_sum]
        by_cases hm : m < 6 * n - 1
        · rw [Finset.sum_eq_single m]
          · simp [coeff_X_pow]
          · intro j _ hjm; simp [coeff_X_pow, Ne.symm hjm]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
        · rw [not_lt] at hm
          rw [hR_coeff_hi m hm, eq_comm]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hne : m ≠ j := by omega
          rw [coeff_C_mul, coeff_X_pow, ite_false hne, mul_zero]
      have hQR_sum : Q_poly * R =
          ∑ j ∈ Finset.range (6 * n - 1), C (R.coeff j) * (X ^ j * Q_poly) := by
        conv_lhs => rw [hR_eq_sum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      unfold callGap
      have hscale_r : ∀ s : Fin M, max 0 (r s - r k) =
          (1 / (64 : ℝ) ^ n) * max 0 ((4 : ℝ) ^ s.val - (4 : ℝ) ^ k.val) := by
        intro s
        dsimp only [r]
        rw [← sub_div, div_eq_inv_mul ((4 : ℝ) ^ s.val - _), one_div,
          mul_max_of_nonneg _ _ (by positivity)]
        simp
      have hdiff_QR : ∀ s : Fin M, l s - t s = (Q_poly * R).coeff s.val := by
        intro s; dsimp only [l, t]; rw [← coeff_sub, hQR]
      simp_rw [hdiff_QR, hQR_sum, coeff_finset_sum, hscale_r]
      have hswap : ∑ i : Fin M,
          (∑ j ∈ Finset.range (6 * n - 1), (C (R.coeff j) * (X ^ j * Q_poly)).coeff i.val) *
            ((1 / (64 : ℝ) ^ n) * max 0 ((4 : ℝ) ^ i.val - (4 : ℝ) ^ k.val)) =
          ∑ j ∈ Finset.range (6 * n - 1),
            (R.coeff j / (64 : ℝ) ^ n) *
              ∑ i : Fin M, (X ^ j * Q_poly).coeff i.val *
                max 0 ((4 : ℝ) ^ i.val - (4 : ℝ) ^ k.val) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_C_mul]; ring
      rw [hswap]
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact mul_nonneg (div_nonneg (hR_nn j) (by positivity))
        (callGap_X_pow_mul_Q_nonneg (by dsimp [M]; omega) k)
  -- Obtain the constructive coupling matrix `C` on `Fin M`!
  obtain ⟨C_mat, hC⟩ := exists_two_row_coupling hr_mono hvalid
  -- Channel 1: Sufficient-statistic compression `7^n → M`
  let P₁ : Fin M → Fin (7 ^ n) → ℝ := fun s p => if gridIdx n p = s then 1 else 0
  have hP₁_nn : ∀ s p, 0 ≤ P₁ s p := fun s p => by dsimp [P₁]; split_ifs <;> norm_num
  have hP₁_sum : ∀ p, ∑ s : Fin M, P₁ s p = 1 := fun p => by
    dsimp [P₁]; simp
  let Φ₁ := measurePrepareDiagCPTP P₁ hP₁_nn hP₁_sum
  -- Channel 2: Blackwell stochastic kernel `M → M`
  let P₂ : Fin M → Fin M → ℝ := fun m k =>
    if l k = 0 then (if m = k then 1 else 0) else C_mat m k / l k
  have hP₂_nn : ∀ m k, 0 ≤ P₂ m k := fun m k => by
    dsimp only [P₂]; split_ifs with h0 hmk
    · norm_num
    · norm_num
    · exact div_nonneg (hC.nonneg m k) (hvalid.l_nonneg k)
  have hP₂_sum : ∀ k, ∑ m : Fin M, P₂ m k = 1 := fun k => by
    dsimp only [P₂]
    by_cases h0 : l k = 0
    · simp [h0]
    · simp only [ite_false h0, ← Finset.sum_div, hC.col_sum k, div_self h0]
  let Φ₂ := measurePrepareDiagCPTP P₂ hP₂_nn hP₂_sum
  -- Channel 3: Conditional grid splitting `M → 7^(n - 1)`
  let wB : Fin 7 → ℝ := fun j => tildeB.coeff j.val
  let bVec : Fin (7 ^ (n - 1)) → ℝ := prodWeight wB (n - 1)
  have hbVec_nn : ∀ p, 0 ≤ bVec p := prodWeight_nonneg (fun j => polyNonneg_tildeB j.val) (n - 1)
  have hbVec_sum : ∀ s : Fin M,
      ∑ p ∈ Finset.univ.filter (fun p : Fin (7 ^ (n - 1)) => finPowSum 7 (n - 1) p + 3 = s.val),
        bVec p = t s := by
    intro s
    dsimp only [t, bVec, wB]
    by_cases hs3 : 3 ≤ s.val
    · have hcoeff : (X ^ 3 * tildeB ^ (n - 1)).coeff s.val = (tildeB ^ (n - 1)).coeff (s.val - 3) := by
        have hidx : s.val = (s.val - 3) + 3 := by omega
        conv_lhs => rw [hidx]
        rw [mul_comm (X ^ 3), show (X : ℝ[X]) ^ 3 = X * X * X by ring,
          ← mul_assoc, ← mul_assoc, coeff_mul_X, coeff_mul_X, coeff_mul_X]
      rw [hcoeff, ← sum_prodWeight_eq_pow_coeff natDegree_tildeB_le (n - 1) (s.val - 3)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have hcoeff0 : (X ^ 3 * tildeB ^ (n - 1)).coeff s.val = 0 := by
        rcases h : s.val with _ | _ | _ | m
        · rw [mul_comm, show (X : ℝ[X]) ^ 3 = X * X * X by ring,
            ← mul_assoc, ← mul_assoc, coeff_mul_X_zero]
        · rw [mul_comm, show (X : ℝ[X]) ^ 3 = X * X * X by ring,
            ← mul_assoc, ← mul_assoc, coeff_mul_X, coeff_mul_X_zero]
        · rw [mul_comm, show (X : ℝ[X]) ^ 3 = X * X * X by ring,
            ← mul_assoc, ← mul_assoc, coeff_mul_X, coeff_mul_X, coeff_mul_X_zero]
        · omega
      rw [hcoeff0]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp; omega
  let p₀ : Fin (7 ^ (n - 1)) := ⟨0, Nat.pow_pos (by norm_num)⟩
  let P₃ : Fin (7 ^ (n - 1)) → Fin M → ℝ := fun p s =>
    if t s = 0 then (if p = p₀ then 1 else 0)
    else (if finPowSum 7 (n - 1) p + 3 = s.val then bVec p / t s else 0)
  have hP₃_nn : ∀ p s, 0 ≤ P₃ p s := fun p s => by
    dsimp only [P₃]; split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (hbVec_nn p) (hvalid.t_nonneg s)
    · norm_num
  have hP₃_sum : ∀ s, ∑ p : Fin (7 ^ (n - 1)), P₃ p s = 1 := fun s => by
    dsimp only [P₃]
    by_cases h0 : t s = 0
    · simp [h0]
    · simp only [ite_false h0]
      have hfilt : ∑ p : Fin (7 ^ (n - 1)),
          (if finPowSum 7 (n - 1) p + 3 = s.val then bVec p / t s else 0) =
          (∑ p ∈ Finset.univ.filter (fun p => finPowSum 7 (n - 1) p + 3 = s.val), bVec p) / t s := by
        rw [Finset.sum_div, Finset.sum_filter]
      rw [hfilt, hbVec_sum s, div_self h0]
  let Φ₃ := measurePrepareDiagCPTP P₃ hP₃_nn hP₃_sum
  -- Compose the three physical CPTP maps: `Φ = Φ₃ ∘ Φ₂ ∘ Φ₁`!
  refine ⟨Φ₃.comp (Φ₂.comp Φ₁), fun i => ?_⟩
  rw [CPTPMap.comp_apply, CPTPMap.comp_apply]
  -- Helper identity for `Φ₂ * P₂` on `(l, r * l)`:
  have hP₂_l : ∀ m : Fin M, ∑ k : Fin M, P₂ m k * l k = t m := by
    intro m
    calc ∑ k : Fin M, P₂ m k * l k
        = ∑ k : Fin M, C_mat m k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [P₂]
          by_cases h0 : l k = 0
          · have hC0 : C_mat m k = 0 := by
              have hle : C_mat m k ≤ ∑ m', C_mat m' k :=
                Finset.single_le_sum (fun m' _ => hC.nonneg m' k) (Finset.mem_univ m)
              rw [hC.col_sum k, h0] at hle
              exact le_antisymm hle (hC.nonneg m k)
            rw [ite_true h0, h0, mul_zero, hC0]
          · rw [ite_false h0, div_mul_cancel₀ _ h0]
      _ = t m := hC.row_sum m
  have hP₂_rl : ∀ m : Fin M, ∑ k : Fin M, P₂ m k * (r k * l k) = r m * t m := by
    intro m
    calc ∑ k : Fin M, P₂ m k * (r k * l k)
        = ∑ k : Fin M, r k * C_mat m k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [P₂]
          by_cases h0 : l k = 0
          · have hC0 : C_mat m k = 0 := by
              have hle : C_mat m k ≤ ∑ m', C_mat m' k :=
                Finset.single_le_sum (fun m' _ => hC.nonneg m' k) (Finset.mem_univ m)
              rw [hC.col_sum k, h0] at hle
              exact le_antisymm hle (hC.nonneg m k)
            rw [ite_true h0, h0, mul_zero, mul_zero, hC0, mul_zero]
          · rw [ite_false h0]
            calc (C_mat m k / l k) * (r k * l k)
                = r k * ((C_mat m k / l k) * l k) := by ring
              _ = r k * C_mat m k := by rw [div_mul_cancel₀ _ h0]
      _ = r m * t m := hC.row_mom m
  have hP₃_t : ∀ p : Fin (7 ^ (n - 1)), ∑ s : Fin M, P₃ p s * t s = bVec p := by
    intro p
    let s_p : Fin M := ⟨finPowSum 7 (n - 1) p + 3, by
      have := finPowSum_le_six_mul (n - 1) p
      dsimp [M]; omega⟩
    rw [Finset.sum_eq_single s_p]
    · dsimp only [P₃]
      by_cases h0 : t s_p = 0
      · rw [ite_true h0, h0, mul_zero]
        have hbp_le : bVec p ≤ t s_p := by
          rw [← hbVec_sum s_p]
          exact Finset.single_le_sum (fun q _ => hbVec_nn q)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        rw [h0] at hbp_le
        exact (le_antisymm hbp_le (hbVec_nn p)).symm
      · rw [ite_false h0, ite_true rfl, div_mul_cancel₀ _ h0]
    · intro s _ hne
      dsimp only [P₃]
      by_cases h0 : t s = 0
      · rw [ite_true h0, h0, mul_zero]
      · have hval_ne : finPowSum 7 (n - 1) p + 3 ≠ s.val :=
          fun h => hne (Fin.ext h.symm)
        rw [ite_false h0, ite_false hval_ne, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hP₃_rt : ∀ p : Fin (7 ^ (n - 1)),
      ∑ s : Fin M, P₃ p s * (r s * t s) =
        ((4 : ℝ) ^ (finPowSum 7 (n - 1) p) / (64 : ℝ) ^ (n - 1)) * bVec p := by
    intro p
    let s_p : Fin M := ⟨finPowSum 7 (n - 1) p + 3, by
      have := finPowSum_le_six_mul (n - 1) p
      dsimp [M]; omega⟩
    have hr_sp : r s_p = (4 : ℝ) ^ (finPowSum 7 (n - 1) p) / (64 : ℝ) ^ (n - 1) := by
      have h64n : (64 : ℝ) ^ n = (64 : ℝ) ^ (n - 1) * 64 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      dsimp only [r, s_p]
      rw [pow_add, h64n, show (4 : ℝ) ^ 3 = 64 by norm_num]
      exact mul_div_mul_right _ _ (by norm_num)
    rw [← hr_sp, ← hP₃_t p]
    rw [Finset.sum_eq_single s_p]
    · rw [Finset.sum_eq_single s_p]
      · ring
      · intro s _ hne
        dsimp only [P₃]
        by_cases h0 : t s = 0
        · rw [ite_true h0, h0, mul_zero]
        · have hval_ne : finPowSum 7 (n - 1) p + 3 ≠ s.val := fun h => hne (Fin.ext h.symm)
          rw [ite_false h0, ite_false hval_ne, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro s _ hne
      dsimp only [P₃]
      by_cases h0 : t s = 0
      · rw [ite_true h0, h0, mul_zero, mul_zero]
      · have hval_ne : finPowSum 7 (n - 1) p + 3 ≠ s.val := fun h => hne (Fin.ext h.symm)
        rw [ite_false h0, ite_false hval_ne, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  fin_cases i
  · -- Row `0` (likelihood-weighted row)
    change Φ₃.apply (Φ₂.apply (Φ₁.apply (matTensorPow (expA7 0) n))) =
      matTensorPow (expB7 0) (n - 1)
    dsimp only [expA7, expB7]
    rw [matTensorPow_diagonal_ofReal, matTensorPow_diagonal_ofReal]
    dsimp only [Φ₁, Φ₂, Φ₃]
    rw [measurePrepareDiagCPTP_apply, measurePrepareDiagCPTP_apply, measurePrepareDiagCPTP_apply]
    have hstep1 : ∀ s : Fin M,
        (∑ p : Fin (7 ^ n), ((P₁ s p : ℝ) : ℂ) *
          (Matrix.diagonal (fun q : Fin (7 ^ n) =>
            ((prodWeight (fun j : Fin 7 => (4 : ℝ) ^ j.val / 64 * tildeA.coeff j.val) n q : ℝ) : ℂ))) p p) =
        ((r s * l s : ℝ) : ℂ) := by
      intro s
      simp only [Matrix.diagonal_apply_eq, prodWeight_likelihood_scale, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum]
      congr 1
      dsimp only [P₁]
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hconst : ∑ x ∈ Finset.univ.filter (fun x : Fin (7 ^ n) => gridIdx n x = s),
          (4 : ℝ) ^ finPowSum 7 n x / 64 ^ n * prodWeight (fun j : Fin 7 => tildeA.coeff j.val) n x =
          r s * ∑ x ∈ Finset.univ.filter (fun x : Fin (7 ^ n) => finPowSum 7 n x = s.val),
            prodWeight (fun j : Fin 7 => tildeA.coeff j.val) n x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr ?_ fun x hx => ?_
        · ext x; simp [gridIdx, Fin.ext_iff]
        · rw [Finset.mem_filter] at hx
          dsimp only [r]; rw [hx.2]
      rw [hconst, sum_prodWeight_eq_pow_coeff natDegree_tildeA_le n s.val]
    simp_rw [hstep1]
    have hstep2 : ∀ m : Fin M,
        (∑ k : Fin M, ((P₂ m k : ℝ) : ℂ) *
          (Matrix.diagonal (fun s : Fin M => ((r s * l s : ℝ) : ℂ))) k k) =
        ((r m * t m : ℝ) : ℂ) := by
      intro m
      simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1
      exact hP₂_rl m
    simp_rw [hstep2]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    simp only [Matrix.diagonal_apply_eq, prodWeight_likelihood_scale, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    congr 1
    exact hP₃_rt p
  · -- Row `1` (base probability row)
    change Φ₃.apply (Φ₂.apply (Φ₁.apply (matTensorPow (expA7 1) n))) =
      matTensorPow (expB7 1) (n - 1)
    dsimp only [expA7, expB7]
    rw [matTensorPow_diagonal_ofReal, matTensorPow_diagonal_ofReal]
    dsimp only [Φ₁, Φ₂, Φ₃]
    rw [measurePrepareDiagCPTP_apply, measurePrepareDiagCPTP_apply, measurePrepareDiagCPTP_apply]
    have hstep1 : ∀ s : Fin M,
        (∑ p : Fin (7 ^ n), ((P₁ s p : ℝ) : ℂ) *
          (Matrix.diagonal (fun q : Fin (7 ^ n) =>
            ((prodWeight (fun j : Fin 7 => tildeA.coeff j.val) n q : ℝ) : ℂ))) p p) =
        ((l s : ℝ) : ℂ) := by
      intro s
      simp only [Matrix.diagonal_apply_eq]
      norm_cast
      dsimp only [P₁, l]
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      rw [← sum_prodWeight_eq_pow_coeff natDegree_tildeA_le n s.val]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [gridIdx, Fin.ext_iff]
    simp_rw [hstep1]
    have hstep2 : ∀ m : Fin M,
        (∑ k : Fin M, ((P₂ m k : ℝ) : ℂ) *
          (Matrix.diagonal (fun s : Fin M => ((l s : ℝ) : ℂ))) k k) =
        ((t m : ℝ) : ℂ) := by
      intro m
      simp only [Matrix.diagonal_apply_eq]
      norm_cast
      exact hP₂_l m
    simp_rw [hstep2]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    simp only [Matrix.diagonal_apply_eq]
    norm_cast
    exact hP₃_t p

end QuantumCritical
