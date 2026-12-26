import QuantumCommon.AdaptiveDual
import QuantumCommon.AdaptiveColumn

/-! Weighted matrix elements of a positive semidefinite matrix. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ} {P Q E : Matrix F F ℂ}

theorem adaptive_point_nonneg (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hp : ∀ i, 0 ≤ p i) (he : E.PosSemidef) :
    0 ≤ (E * P).trace.re := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < (32/31 : ℝ)^2)
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (adaptive_dual_trace x p hP he)
  rw [prefix_eval]
  exact mul_nonneg (hp i) (he.re_dotProduct_nonneg _)

theorem adaptive_point (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : E.PosSemidef) :
    ∑ i, ∑ j, Real.sqrt (p i * q j) * ‖star (x i) ⬝ᵥ (E *ᵥ y j)‖ ≤
      2 * (d : ℝ) * Real.sqrt ((E * P).trace.re * (E * Q).trace.re) := by
  have ha := adaptive_point_nonneg x p hP hp he
  have hb := adaptive_point_nonneg y q hQ hq he
  have sx := (adaptive_dual_trace x p hP he).trans (mul_le_mul_of_nonneg_right
    (by norm_num : (32/31 : ℝ)^2 ≤ 2) ha)
  have sy := (adaptive_dual_trace y q hQ he).trans (mul_le_mul_of_nonneg_right
    (by norm_num : (32/31 : ℝ)^2 ≤ 2) hb)
  refine adaptive_column_le ?_ ?_ ha hb sx sy ?_
  · intro i
    rw [prefix_eval]
    exact mul_nonneg (hp i) (he.re_dotProduct_nonneg _)
  · intro j
    rw [prefix_eval]
    exact mul_nonneg (hq j) (he.re_dotProduct_nonneg _)
  · intro i j
    have h := mul_nonneg (hp i) (hq j)
    rw [mul_pow, Real.sq_sqrt h, prefix_eval, prefix_eval]
    refine (mul_le_mul_of_nonneg_left (psd_cauchy_schwarz he (y j) (x i)) h).trans_eq ?_
    ring

theorem adaptive_point_zero (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : E.PosSemidef)
    (i j : Fin d) (hij : 0 < p i * q j)
    (hz : (E * P).trace.re * (E * Q).trace.re = 0) :
    star (x i) ⬝ᵥ (E *ᵥ y j) = 0 := by
  have ht := adaptive_point x y p q hP hQ hp hq he
  rw [hz, Real.sqrt_zero, mul_zero] at ht
  have hn (s t : Fin d) :
      0 ≤ Real.sqrt (p s * q t) * ‖star (x s) ⬝ᵥ (E *ᵥ y t)‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hi := (Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ => hn s t)
    (Finset.mem_univ i)).trans ht
  have hj := (Finset.single_le_sum (fun t _ => hn i t) (Finset.mem_univ j)).trans hi
  exact norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hj (Real.sqrt_pos.mpr hij)) (norm_nonneg _))

end QuantumCommon
