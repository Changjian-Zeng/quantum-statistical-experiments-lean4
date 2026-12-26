import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

namespace QuantumCommon

open Polynomial

def spinPoly (c s : ℝ) (h j : ℕ) : ℝ[X] :=
  (C c + C s * X) ^ (h - j) * (C s - C c * X) ^ j

def spinCoeff (c s : ℝ) (h j i : ℕ) : ℝ :=
  (spinPoly c s h j).coeff i

theorem spin_coeff_zero (c s : ℝ) (h j : ℕ) :
    spinCoeff c s h j 0 = c ^ (h - j) * s ^ j := by
  simp [spinCoeff, spinPoly, coeff_zero_eq_eval_zero]

private theorem spin_factor (A : ℝ[X]) (n : ℕ) :
    A * derivative (A ^ n) = (n : ℝ[X]) * derivative A * A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivative_mul, mul_add, ← mul_assoc, ih, Nat.cast_succ]
    ring

private theorem spin_product (A B : ℝ[X]) (m n : ℕ) :
    A * B * derivative (A ^ m * B ^ n) =
      ((m : ℝ[X]) * derivative A * B + (n : ℝ[X]) * derivative B * A) *
        (A ^ m * B ^ n) := by
  rw [derivative_mul]
  calc
    _ = (A * derivative (A ^ m)) * B * B ^ n +
        (B * derivative (B ^ n)) * A * A ^ m := by ring
    _ = _ := by rw [spin_factor, spin_factor]; ring

private theorem spin_identity {c s : ℝ} {h j : ℕ} (hj : j ≤ h) (hu : c ^ 2 + s ^ 2 = 1) :
    C (c * s) * derivative (spinPoly c s h j) +
      X * (C (s ^ 2 - c ^ 2) * derivative (spinPoly c s h j)) -
      X * (X * (C (c * s) * derivative (spinPoly c s h j))) =
    C ((h : ℝ) * s ^ 2 - j) * spinPoly c s h j -
      X * (C ((h : ℝ) * c * s) * spinPoly c s h j) := by
  let A : ℝ[X] := C c + C s * X
  let B : ℝ[X] := C s - C c * X
  have dA : derivative A = C s := by simp [A]
  have dB : derivative B = -C c := by simp [B]
  have hq : (C c) ^ 2 + (C s) ^ 2 = (1 : ℝ[X]) := by
    simpa only [map_add, map_pow, map_one] using congrArg (C : ℝ →+* ℝ[X]) hu
  have hl := spin_product A B (h - j) j
  rw [dA, dB, Nat.cast_sub hj] at hl
  have hm : ((h : ℝ[X]) - (j : ℝ[X])) * C s * B + (j : ℝ[X]) * (-C c) * A =
      C ((h : ℝ) * s ^ 2 - j) - X * C ((h : ℝ) * c * s) := by
    unfold A B
    simp only [map_sub, map_mul, map_natCast, map_pow]
    linear_combination -(j : ℝ[X]) * hq
  rw [hm] at hl
  change A * B * derivative (spinPoly c s h j) = _ * spinPoly c s h j at hl
  calc
    _ = A * B * derivative (spinPoly c s h j) := by
      unfold A B
      simp only [map_mul, map_sub, map_pow]
      ring
    _ = _ := by rw [hl]; ring

theorem spin_start {c s : ℝ} {h j : ℕ} (hj : j ≤ h) (hu : c ^ 2 + s ^ 2 = 1) :
    c * s * spinCoeff c s h j 1 = ((h : ℝ) * s ^ 2 - j) * spinCoeff c s h j 0 := by
  have H := congrArg (fun p : ℝ[X] => p.coeff 0) (spin_identity hj hu)
  simp only [coeff_sub, coeff_add, coeff_X_mul_zero, coeff_C_mul, coeff_derivative,
    Nat.cast_zero, zero_add, mul_one, add_zero, sub_zero] at H
  exact H

private theorem spin_scaled (k : ℝ) (P : ℝ[X]) (n : ℕ) :
    (X * (C k * derivative P)).coeff n = k * (n : ℝ) * P.coeff n := by
  cases n with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ n =>
    rw [coeff_X_mul, coeff_C_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem spin_step {c s : ℝ} {h j i : ℕ} (hj : j ≤ h) (hu : c ^ 2 + s ^ 2 = 1)
    (hi : 1 ≤ i) :
    c * s * ((i : ℝ) + 1) * spinCoeff c s h j (i + 1) =
      ((h : ℝ) * s ^ 2 - j - (s ^ 2 - c ^ 2) * i) * spinCoeff c s h j i -
        c * s * ((h : ℝ) - i + 1) * spinCoeff c s h j (i - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have H := congrArg (fun p : ℝ[X] => p.coeff (n + 1)) (spin_identity hj hu)
  simp only [coeff_sub, coeff_add, coeff_X_mul, spin_scaled, coeff_C_mul,
    coeff_derivative, Nat.cast_add, Nat.cast_one] at H
  unfold spinCoeff
  rw [Nat.succ_sub_one, Nat.cast_succ]
  linear_combination H

end QuantumCommon
