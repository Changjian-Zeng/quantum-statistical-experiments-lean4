import PolarBoundTrace
import FullSchwarz

noncomputable section
namespace TargetForms
open Matrix QCert CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

theorem polar_metric {D : Type} [Fintype D] {H : Sq D} (h : H.PosDef) (Z Q : Sq D)
    (b : ∀ x : D → ℂ, ‖star x ⬝ᵥ (Z *ᵥ x)‖ ≤ (star x ⬝ᵥ (H *ᵥ x)).re) :
    ‖(Z * Qᴴ).trace‖ ^ 2 ≤ 4 * (Z.rank : ℝ) * (Q * H * Qᴴ * H).trace.re := by
  classical
  let R := CFC.sqrt H
  have r : R * R⁻¹ = 1 := form_root_mul_inv h
  have l : R⁻¹ * R = 1 := mul_eq_one_comm.mp r
  have ri : (R⁻¹)ᴴ = R⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, show Rᴴ = R from form_root_self H]
  have unit : R⁻¹ * H * R⁻¹ = 1 := by
    have sq : R * R = H := CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
    rw [← sq, ← Matrix.mul_assoc, l, Matrix.one_mul, r]
  have e (M : Sq D) (x : D → ℂ) :
      star x ⬝ᵥ ((R⁻¹ * M * R⁻¹) *ᵥ x) =
        star (R⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ (R⁻¹ *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, ri]
  let T := R⁻¹ * Z * R⁻¹
  have bound (x : D → ℂ) : ‖star x ⬝ᵥ (T *ᵥ x)‖ ≤ (star x ⬝ᵥ x).re := by
    have a := b (R⁻¹ *ᵥ x)
    rw [← e Z, ← e H, unit, Matrix.one_mulVec] at a
    exact a
  have rk : T.rank ≤ Z.rank :=
    (Matrix.rank_mul_le_left (R⁻¹ * Z) R⁻¹).trans (Matrix.rank_mul_le_right _ _)
  have up : (Tᴴ * T).trace.re ≤ 4 * (Z.rank : ℝ) :=
    (polar_trace bound).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rk) (by norm_num))
  exact (full_schwarz h Z Q).trans (mul_le_mul_of_nonneg_right up (full_trace_nonneg h Q))

end TargetForms
#print axioms TargetForms.polar_metric
