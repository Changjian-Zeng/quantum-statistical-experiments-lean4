import QuantumCommon.JdGramGeometry
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I]

def atAngleU (E Q : Sq I) (s : ℝ) := ((s:ℂ)⁻¹) • (E * Q)
def atAngleF (E Q : Sq I) (s : ℝ) := (atAngleU E Q s)ᴴ * atAngleU E Q s

structure AtAngle (P Q E : Sq I) (s : ℝ) : Prop where
  pH : P.IsHermitian
  p2 : P * P = P
  qH : Q.IsHermitian
  q2 : Q * Q = Q
  eH : E.IsHermitian
  e2 : E * E = E
  ne : E ≠ 0
  pos : 0 < s
  eig : P * Q * P * E = ((s^2:ℝ):ℂ) • E

variable {P Q E : Sq I} {s : ℝ}

theorem AtAngle.PE (h : AtAngle P Q E s) : P * E = E := by
  have he := congrArg (P * ·) h.eig
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.p2, h.eig,
    Matrix.mul_smul] at he
  exact (smul_right_injective _ (show ((s^2:ℝ):ℂ) ≠ 0 by exact_mod_cast (sq_pos_of_pos h.pos).ne')) he.symm

theorem AtAngle.EP (h : AtAngle P Q E s) : E * P = E := by
  simpa only [conjTranspose_mul, h.pH.eq, h.eH.eq] using congrArg Matrix.conjTranspose h.PE

theorem AtAngle.EQE (h : AtAngle P Q E s) : E * Q * E = ((s^2:ℝ):ℂ) • E := by
  have he := congrArg (E * ·) h.eig
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.EP,
    Matrix.mul_assoc _ P E, h.PE, Matrix.mul_smul, h.e2] at he
  exact he

theorem AtAngle.adj (h : AtAngle P Q E s) :
    (atAngleU E Q s)ᴴ = ((s:ℂ)⁻¹) • (Q * E) := by
  simp [atAngleU, conjTranspose_smul, h.eH.eq, h.qH.eq]

theorem AtAngle.UU (h : AtAngle P Q E s) : atAngleU E Q s * (atAngleU E Q s)ᴴ = E := by
  rw [h.adj, atAngleU, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_assoc E Q Q, h.q2, h.EQE, smul_smul, smul_smul, Complex.ofReal_pow]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [show (s:ℂ)⁻¹ * (s:ℂ)⁻¹ * (s:ℂ)^2 = 1 by field_simp, one_smul]

theorem AtAngle.EU (h : AtAngle P Q E s) : E * atAngleU E Q s = atAngleU E Q s := by
  rw [atAngleU, Matrix.mul_smul, ← Matrix.mul_assoc, h.e2]

theorem AtAngle.UQ (h : AtAngle P Q E s) : atAngleU E Q s * Q = atAngleU E Q s := by
  rw [atAngleU, Matrix.smul_mul, Matrix.mul_assoc, h.q2]

theorem AtAngle.UF (h : AtAngle P Q E s) :
    atAngleU E Q s * atAngleF E Q s = atAngleU E Q s := by
  rw [atAngleF, ← Matrix.mul_assoc, h.UU, h.EU]

theorem AtAngle.FH (_h : AtAngle P Q E s) : (atAngleF E Q s).IsHermitian :=
  (posSemidef_conjTranspose_mul_self _).isHermitian

theorem AtAngle.F2 (h : AtAngle P Q E s) : atAngleF E Q s * atAngleF E Q s = atAngleF E Q s := by
  rw [show atAngleF E Q s * atAngleF E Q s =
    (atAngleU E Q s)ᴴ * (atAngleU E Q s * atAngleF E Q s) from Matrix.mul_assoc _ _ _, h.UF]
  rfl

theorem AtAngle.FQ (h : AtAngle P Q E s) : atAngleF E Q s * Q = atAngleF E Q s := by
  rw [atAngleF, Matrix.mul_assoc, h.UQ]

theorem AtAngle.QF (h : AtAngle P Q E s) : Q * atAngleF E Q s = atAngleF E Q s := by
  simpa only [conjTranspose_mul, h.qH.eq, h.FH.eq] using congrArg Matrix.conjTranspose h.FQ

theorem AtAngle.EUstar (h : AtAngle P Q E s) : E * (atAngleU E Q s)ᴴ = (s:ℂ) • E := by
  rw [h.adj, Matrix.mul_smul, ← Matrix.mul_assoc, h.EQE, smul_smul, Complex.ofReal_pow]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [show (s:ℂ)⁻¹ * (s:ℂ)^2 = s by field_simp]

theorem AtAngle.EF (h : AtAngle P Q E s) : E * atAngleF E Q s = (s:ℂ) • atAngleU E Q s := by
  rw [atAngleF, ← Matrix.mul_assoc, h.EUstar, Matrix.smul_mul, h.EU]

theorem AtAngle.trF (h : AtAngle P Q E s) : (atAngleF E Q s).trace = E.trace := by
  rw [atAngleF, trace_mul_comm, h.UU]

theorem AtAngle.trU (h : AtAngle P Q E s) :
    (atAngleU E Q s).trace = E.trace * (s:ℂ) := by
  have he : atAngleU E Q s * E = (s:ℂ) • E := by
    have ht := congrArg Matrix.conjTranspose h.EUstar
    simpa [conjTranspose_smul, h.eH.eq] using ht
  rw [← h.EU, trace_mul_comm, he, trace_smul, smul_eq_mul, mul_comm]

end QuantumCommon
