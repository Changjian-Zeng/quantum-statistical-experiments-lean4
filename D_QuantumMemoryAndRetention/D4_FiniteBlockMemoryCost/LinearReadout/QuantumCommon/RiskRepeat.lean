import QuantumCommon.RiskTensor
import QuantumCommon.ReadoutBinary

/-! A three-outcome unambiguous experiment on any number of independent copies. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Outcome two means every copy failed. Outcome one has precedence over zero. -/
theorem risk_repeat {P Q : Matrix F F ℂ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (E : Fin 3 → Matrix F F ℂ) (he : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1)
    (h₁ : testRow E P 1 = 0) (h₀ : testRow E Q 0 = 0) (n : ℕ) :
    ∃ T : Fin 3 → Matrix (Fin n → F) (Fin n → F) ℂ,
      (∀ i, (T i).PosSemidef) ∧ (∑ i, T i = 1) ∧
      testRow T (tensorPowerMat P n) 1 = 0 ∧ testRow T (tensorPowerMat Q n) 0 = 0 ∧
      testRow T (tensorPowerMat P n) 2 = (testRow E P 2)^n ∧
      testRow T (tensorPowerMat Q n) 2 = (testRow E Q 2)^n := by
  let B := E 0 + E 2
  have hb : B.PosSemidef := (he 0).add (he 2)
  have hsum : B + E 1 = 1 := by
    rw [Fin.sum_univ_three] at hs
    unfold B
    rw [add_right_comm]
    exact hs
  have hu : B ≤ 1 := by
    rw [← hsum]
    exact le_add_of_nonneg_right (he 1).nonneg
  have hl : E 2 ≤ B := le_add_of_nonneg_left (he 0).nonneg
  have hp' : ((1 : Matrix F F ℂ) * P).trace.re = (B * P).trace.re := by
    unfold testRow at h₁
    rw [← hsum, Matrix.add_mul, trace_add, Complex.add_re, h₁, add_zero]
  have hq' : (B * Q).trace.re = (E 2 * Q).trace.re := by
    unfold testRow at h₀
    rw [show B = E 0 + E 2 from rfl, Matrix.add_mul, trace_add, Complex.add_re, h₀, zero_add]
  let U := tensorPowerMat (1 : Matrix F F ℂ) n
  let V := tensorPowerMat B n
  let W := tensorPowerMat (E 2) n
  let T : Fin 3 → Matrix (Fin n → F) (Fin n → F) ℂ := ![V-W, U-V, W]
  refine ⟨T, ?_, ?_, ?_, ?_, risk_tensor_expect (he 2) hp n, risk_tensor_expect (he 2) hq n⟩
  · intro i
    fin_cases i
    · exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (risk_tensor_mono (he 2) hl n))
    · exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (risk_tensor_mono hb hu n))
    · exact tensorPowerMat_posSemidef (he 2) n
  · rw [Fin.sum_univ_three]
    change V - W + (U - V) + W = 1
    rw [show U = 1 from tensorPowerMat_one n]
    abel
  · change ((U - V) * tensorPowerMat P n).trace.re = 0
    unfold U V
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, risk_tensor_expect Matrix.PosSemidef.one hp,
      risk_tensor_expect hb hp, hp', sub_self]
  · change ((V - W) * tensorPowerMat Q n).trace.re = 0
    unfold V W
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, risk_tensor_expect hb hq,
      risk_tensor_expect (he 2) hq, hq', sub_self]

end QuantumCommon
