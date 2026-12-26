import QuantumCommon.IndexPathBounds

/-! Positive-frequency comparison using a finite quadrature.
The equality of the matrix averages is imposed before summing squares. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

omit [Fintype J] in
theorem indexAverage_square {L : Sq I} (hl : L.PosSemidef)
    (P : Z → Matrix I J ℂ) (K : Matrix I J ℂ)
    (h : ∑ z, P z = Fintype.card Z • K) :
    ((∑ z, (P z)ᴴ * L * P z) - Fintype.card Z • (Kᴴ * L * K)).PosSemidef := by
  let R := fun z => P z - K
  have he : (∑ z, R z) = 0 := by simp [R,Finset.sum_sub_distrib,h]
  have hf : (∑ z, (R z)ᴴ) = 0 := by rw [← conjTranspose_sum,he,conjTranspose_zero]
  have e (z : Z) : (P z)ᴴ * L * P z =
      (R z)ᴴ * L * R z + (R z)ᴴ * L * K + Kᴴ * L * R z + Kᴴ * L * K := by
    have hz : P z = R z + K := (sub_add_cancel (P z) K).symm
    rw [hz,conjTranspose_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,← add_assoc]
  simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Matrix.mul_sum, ← Matrix.sum_mul, he,hf, Matrix.zero_mul, Matrix.mul_zero,
    add_zero,add_sub_cancel_right]
  exact posSemidef_sum _ fun z _ => hl.conjTranspose_mul_mul_same _

variable [DecidableEq I] [DecidableEq J]

theorem indexAverage_kraus (T : CPTPMap I J) {L : Sq I} (hl : L.PosSemidef)
    (P : Z → Sq I) (Q : Z → Sq J)
    (h : ∀ K : Matrix I J ℂ, ∑ z, P z * K * Q z = Fintype.card Z • K) :
    ((∑ z, (Q z)ᴴ * T.apply ((P z)ᴴ * L * P z) * Q z) -
      Fintype.card Z • T.apply L).PosSemidef := by
  have e := posSemidef_sum Finset.univ (fun k _ =>
    indexAverage_square hl (fun z => P z * (T.kraus k)ᴴ * Q z)
      (T.kraus k)ᴴ (h (T.kraus k)ᴴ))
  simp only [Finset.sum_sub_distrib,← Finset.smul_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc] at e
  rw [Finset.sum_comm] at e
  simpa only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc] using e

theorem indexAverage_trace [Nonempty Z] (T : CPTPMap I J) {L : Sq I} {U : Sq J}
    (hl : L.PosSemidef) (P : Z → Sq I) (Q : Z → Sq J)
    (h : ∀ K : Matrix I J ℂ, ∑ z, P z * K * Q z = Fintype.card Z • K)
    (hu : ∀ z, (U - (Q z)ᴴ * T.apply ((P z)ᴴ * L * P z) * Q z).PosSemidef) :
    L.trace.re ≤ U.trace.re := by
  have e := posSemidef_sum Finset.univ (fun z _ => hu z)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ] at e
  have v := e.add (indexAverage_kraus T hl P Q h)
  rw [sub_add_sub_cancel] at v
  have b := (Complex.nonneg_iff.mp v.trace_nonneg).1
  rw [trace_sub,trace_smul,trace_smul,T.apply_trace,Complex.sub_re] at b
  simpa [nsmul_eq_mul, sub_nonneg, (show (0:ℝ) < Fintype.card Z by positivity)] using b

end QuantumCommon
