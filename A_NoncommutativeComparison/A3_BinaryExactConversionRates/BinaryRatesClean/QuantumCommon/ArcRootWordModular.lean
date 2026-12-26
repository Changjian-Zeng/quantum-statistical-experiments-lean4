import QuantumCommon.ArcRootWordPair

/-! A third moment containing two letters conjugated by the square of
the reference. This operation is the real-power continuation of the
modular action. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {R : Sq I}

def arcRootWordModular (R B : Sq I) : ℂ :=
  let S := indexRelative R B
  let T := (R*R) * S * (R⁻¹ * R⁻¹)
  (R * S * T * T).trace

private theorem arcRootWord_modular_reduce (P Q B : Sq I)
    (h₁ : Q * R = 1) (h₃ : P * R * P = 1)
    (h₄ : P * R = R * P) (h₅ : P * P = Q) :
    let S := P * B * P
    let T := (R*R) * S * (Q*Q)
    (R * S * T * T).trace = (B * R * B * Q * B * (Q*Q)).trace := by
  intro S T
  have hQQ : Q*Q * (R*R) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q Q R,h₁,Matrix.mul_one,h₁]
  have hPR : P * (R*R) * P = R := by
    rw [← Matrix.mul_assoc,h₄,Matrix.mul_assoc R P R,Matrix.mul_assoc,h₃,Matrix.mul_one]
  have hPQ : P * (Q*Q) * (R*P) = Q*Q := by
    rw [Matrix.mul_assoc P,← Matrix.mul_assoc (Q*Q), Matrix.mul_assoc Q Q R,h₁,
      Matrix.mul_one,← h₅]
    simp only [Matrix.mul_assoc]
  have hTT : T*T = R*R * S * S * (Q*Q) := by
    unfold T
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q (R * _),← Matrix.mul_assoc R R (S * (Q*Q)),
      ← Matrix.mul_assoc (Q*Q) (R*R),hQQ,Matrix.one_mul]
  calc
    _ = ((R*P) * (B * (P * (R*R) * P) * B * (P*P) * B * (P * (Q*Q)))).trace := by
      rw [Matrix.mul_assoc (R*S),hTT]
      simp only [S,Matrix.mul_assoc]
    _ = _ := by
      rw [trace_mul_comm,hPR,h₅,Matrix.mul_assoc _ (P * (Q * Q)),hPQ]

theorem arcRootWord_modular (hr : R.PosDef) (B : Sq I) :
    arcRootWordModular R B = (B * R * B * R⁻¹ * B * (R⁻¹ * R⁻¹)).trace := by
  have hu := R.isUnit_iff_isUnit_det.mp hr.isUnit
  have he : mpow R (-1/2) * R = R * mpow R (-1/2) := by
    conv_lhs => rhs; rw [← mpow_one hr]
    conv_rhs => lhs; rw [← mpow_one hr]
    rw [← mpow_add hr,← mpow_add hr,add_comm]
  have eq : mpow R (-1/2) * mpow R (-1/2) = R⁻¹ := by
    apply hr.isUnit.mul_right_cancel
    rw [Matrix.nonsing_inv_mul _ hu,Matrix.mul_assoc,he,← Matrix.mul_assoc,
      (mean_sqrt_products hr).2.2.2]
  exact arcRootWord_modular_reduce _ _ B (Matrix.nonsing_inv_mul _ hu)
    (mean_sqrt_products hr).2.2.2 he eq

end QuantumCommon
