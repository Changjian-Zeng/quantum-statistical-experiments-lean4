import QuantumCommon.AtAngleCore
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] {P Q E : Sq I} {s : ℝ}

theorem atAngle_proj_pos (h : P.IsHermitian) (he : P * P = P) : P.PosSemidef := by
  simpa only [h.eq, he] using posSemidef_conjTranspose_mul_self P

theorem atAngle_proj_le (hp : P.IsHermitian) (hp2 : P * P = P)
    (he : E.IsHermitian) (he2 : E * E = E) (hpe : P * E = E) : E ≤ P := by
  have hep : E * P = E := by
    simpa only [conjTranspose_mul, he.eq, hp.eq] using congrArg Matrix.conjTranspose hpe
  apply sub_nonneg.mp
  apply PosSemidef.nonneg
  apply atAngle_proj_pos (hp.sub he)
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp2, he2, hpe, hep, sub_self, sub_zero]

theorem AtAngle.Ele (h : AtAngle P Q E s) : E ≤ P :=
  atAngle_proj_le h.pH h.p2 h.eH h.e2 h.PE

theorem AtAngle.Fle (h : AtAngle P Q E s) : atAngleF E Q s ≤ Q :=
  atAngle_proj_le h.qH h.q2 h.FH h.F2 h.QF

theorem AtAngle.Etrace (h : AtAngle P Q E s) : E.trace = (E.trace.re : ℂ) := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (atAngle_proj_pos h.eH h.e2).trace_nonneg).2.symm

theorem AtAngle.trace_pos (h : AtAngle P Q E s) : 0 < E.trace.re := by
  have hp := atAngle_proj_pos h.eH h.e2
  refine lt_of_le_of_ne (Complex.nonneg_iff.mp hp.trace_nonneg).1 ?_
  intro ht
  apply h.ne
  exact hp.trace_eq_zero_iff.mp (h.Etrace.trans (by rw [← ht, Complex.ofReal_zero]))

theorem AtAngle.le_one (h : AtAngle P Q E s) : s ≤ 1 := by
  have hk : (E - E * Q * E).PosSemidef := by
    classical
    have hu := (sub_nonneg.mpr (atAngle_proj_le (P := (1 : Sq I)) isHermitian_one
      (Matrix.one_mul _) h.qH h.q2 (Matrix.one_mul _))).posSemidef
    simpa only [h.eH.eq, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_mul, h.e2] using hu.conjTranspose_mul_mul_same E
  rw [h.EQE] at hk
  have ht := (Complex.nonneg_iff.mp hk.trace_nonneg).1
  rw [trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at ht
  by_contra! hs
  nlinarith [mul_pos (show 0 < s^2-1 by nlinarith) h.trace_pos]

theorem AtAngle.returnData (h : AtAngle P Q E s) :
    let U := atAngleU E Q s
    E * Eᴴ = E ∧ Uᴴ * (Uᴴ)ᴴ = atAngleF E Q s ∧
    (Eᴴ*E).trace = (E.trace.re:ℂ) ∧ ((Uᴴ)ᴴ*Uᴴ).trace = (E.trace.re:ℂ) ∧
    (Eᴴ*Uᴴ).trace = (E.trace.re:ℂ)*(s:ℂ) := by
  dsimp only
  rw [h.eH.eq, h.e2, conjTranspose_conjTranspose, h.UU, h.EUstar, trace_smul,
    smul_eq_mul, mul_comm, h.Etrace]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end QuantumCommon
