import Mathlib

namespace ChebyshevSelector

open Polynomial Polynomial.Chebyshev Real Finset

scoped notation "FilterSteps" => (fun (m a : ℕ) => ⌈2 * Real.sqrt ((m:ℝ) / a)⌉₊)
scoped notation "FilterRounds" => (fun (m K : ℕ) =>
  ⌈100 * (K:ℝ) * Real.log (Real.exp 1 * m / K)⌉₊)

theorem cheb_unit (j : ℕ) {x : ℝ} (h : -1 ≤ x) (h' : x ≤ 1) :
    |(T ℝ j).eval x| ≤ 1 := by
  rw [← Real.cos_arccos h h',T_real_cos]
  exact Real.abs_cos_le_one _

theorem cheb_recur (j : ℕ) (x : ℝ) :
    (T ℝ (↑(j+1+1) : ℤ)).eval x =
      2 * x * (T ℝ (↑(j+1) : ℤ)).eval x - (T ℝ j).eval x := by
  rw [show (↑(j+1+1) : ℤ) = (j:ℤ) + 2 by omega, T_add_two]
  simp

theorem cheb_growth (j : ℕ) {x : ℝ} (h : 1 ≤ x) :
    1 + (j:ℝ)^2 * (x-1) ≤ (T ℝ j).eval x ∧
    (2 * (j:ℝ) + 1) * (x-1) ≤ (T ℝ (↑(j+1) : ℤ)).eval x - (T ℝ j).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu : 1 + (↑(j+1) : ℝ)^2 * (x-1) ≤ (T ℝ (↑(j+1) : ℤ)).eval x := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih.1,ih.2]
    have ht : 1 ≤ (T ℝ (↑(j+1) : ℤ)).eval x :=
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))).trans hu
    refine ⟨hu,?_⟩
    rw [cheb_recur, Nat.cast_add (R := ℝ),Nat.cast_one]
    linarith only [ih.2,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]

theorem cheb_ge_one (j : ℕ) {x : ℝ} (h : 1 ≤ x) : 1 ≤ (T ℝ j).eval x :=
  (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))).trans (cheb_growth j h).1

theorem cheb_mono (j : ℕ) {x y : ℝ} (h : 1 ≤ x) (h' : x ≤ y) :
    (T ℝ j).eval x ≤ (T ℝ j).eval y ∧
    (T ℝ (↑(j+1) : ℤ)).eval x - (T ℝ j).eval x ≤
      (T ℝ (↑(j+1) : ℤ)).eval y - (T ℝ j).eval y := by
  induction j with
  | zero => simpa
  | succ j ih =>
    have hu : (T ℝ (↑(j+1) : ℤ)).eval x ≤ (T ℝ (↑(j+1) : ℤ)).eval y := by
      linarith only [ih.1,ih.2]
    refine ⟨hu,?_⟩
    rw [cheb_recur,cheb_recur]
    linarith only [ih.2, mul_le_mul (sub_le_sub_right h' 1) hu
      (zero_le_one.trans (cheb_ge_one (j+1) h)) (sub_nonneg.mpr (h.trans h'))]

theorem cheb_degree (j : ℕ) (a b : ℝ) :
    ((T ℝ j).comp (C a - C b * X)).natDegree ≤ j := by
  rw [natDegree_comp,natDegree_T,Int.natAbs_natCast]
  refine le_trans (Nat.mul_le_mul_left j ?_) (Nat.mul_one j).le
  exact (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

end ChebyshevSelector
