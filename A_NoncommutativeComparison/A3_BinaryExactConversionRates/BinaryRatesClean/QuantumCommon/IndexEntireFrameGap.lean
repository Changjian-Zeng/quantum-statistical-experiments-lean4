import QuantumCommon.MeanBlockMetric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The difference between two quadratic forms is a squared commutator. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I : Type} [Fintype I] [DecidableEq I] {A B P : Sq I}

/-- The quadratic trace obtained by inserting the inverse of the reference. -/
def indexQuadratic (A B : Sq I) : ℝ :=
  (B * (mpow A (-1/2) * mpow A (-1/2)) * B).trace.re

theorem commute_inverse_half_iff (ha : A.PosDef) :
    Commute (mpow A (-1/2)) B ↔ Commute A B := by
  constructor
  · intro h
    have e : Commute (mpow (mpow A (-1/2)) (-2)) B :=
      h.cfc_real (fun x : ℝ => x ^ (-2:ℝ))
    rw [mpow_mpow ha, show (-1/2:ℝ) * (-2) = 1 by norm_num, mpow_one ha] at e
    exact e
  · intro h
    exact h.cfc_real (fun x : ℝ => x ^ (-1/2:ℝ))

omit [DecidableEq I] in
theorem commutator_square_trace (hp : P.IsHermitian) (hb : B.IsHermitian) :
    ((P * B - B * P)ᴴ * (P * B - B * P)).trace.re =
      2 * ((B * (P * P) * B).trace.re - (P * B * P * B).trace.re) := by
  have e : ((B * P) * (P * B)).trace = (B * (P * P) * B).trace := by
    simp only [Matrix.mul_assoc]
  have f : ((B * P) * (B * P)).trace = (P * B * P * B).trace := by
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have g : ((P * B) * (P * B)).trace = (P * B * P * B).trace := by
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hp.eq, hb.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_comm (P * B) (B * P), e, f, g]
  simp only [Complex.sub_re]
  ring

/-- The maximal quadratic trace agrees with the symmetric pairing exactly
when the reference and the test matrix commute. -/
theorem indexQuadratic_comparison (ha : A.PosDef) (hb : B.IsHermitian) :
    meanPair A B B ≤ indexQuadratic A B ∧
      (meanPair A B B = indexQuadratic A B ↔ Commute A B) := by
  let P := mpow A (-1/2)
  let Z := P * B - B * P
  have he : (Zᴴ * Z).trace.re = 2 * (indexQuadratic A B - meanPair A B B) :=
    commutator_square_trace (mpow_posDef ha (-1/2)).1 hb
  have hn := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  have hz : (Zᴴ * Z).trace.re = 0 ↔ Z = 0 := by
    constructor
    · intro h
      exact trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext h hn.2.symm)
    · intro h
      rw [h, Matrix.mul_zero, trace_zero, Complex.zero_re]
  have hc : Z = 0 ↔ Commute A B := by
    rw [← commute_inverse_half_iff ha]
    exact sub_eq_zero
  rw [← hc, ← hz]
  constructor
  · linarith [hn.1]
  · constructor <;> intro h <;> linarith

end QuantumCommon
