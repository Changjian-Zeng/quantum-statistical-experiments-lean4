import DcReserve
import QuantumCommon.IndexOrderTensor
import QuantumCommon.CalibBound

namespace DirectionalCalibration
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem reserve_trace (E X Y : Sq I) (he : E.PosSemidef) (h : X ≤ Y) :
    (E * X).trace.re ≤ (E * Y).trace.re := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.nonneg
  have t := posSemidef_trace_re_nonneg ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same B)
  rw [Matrix.trace_mul_cycle,← Matrix.star_eq_conjTranspose,← hB,Matrix.mul_sub,trace_sub,
    Complex.sub_re] at t
  exact sub_nonneg.mp t

theorem reserve_word_dominance (X : Sq I) (hx : X.PosSemidef)
    (u : I → ℂ) (hu : u ∈ LinearMap.range X.mulVecLin) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (E : Sq (Fin n → I)), E.PosSemidef →
      (star (wordVec u n) ⬝ᵥ (E *ᵥ wordVec u n)).re ≤
        C ^ n * ‖(E * tensorPowerMat X n).trace‖ := by
  have hr : LinearMap.range (vecProj u).mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have h : (vecProj u).col i = star (u i) • u := funext fun j => mul_comm _ _
    rw [h]
    exact Submodule.smul_mem _ _ hu
  obtain ⟨C,hC,h⟩ := calib_dominated (vecProj_posSemidef u) hx hr
  refine ⟨C+1,by linarith,?_⟩
  intro n E he
  have ho : tensorPowerMat (vecProj u) n ≤ tensorPowerMat ((C:ℂ) • X) n :=
    Matrix.le_iff.mpr (indexOrder_tensor_mono (vecProj_posSemidef u) (Matrix.le_iff.mp h) n)
  have ht : tensorPowerMat (vecProj u) n = vecProj (wordVec u n) := by
    ext x y
    simp only [tensorPowerMat_apply,vecProj_apply,wordVec,prod_mul_distrib,star_prod]
  have hs : tensorPowerMat ((C:ℂ) • X) n = ((C ^ n : ℝ) : ℂ) • tensorPowerMat X n := by
    ext x y
    simp [tensorPowerMat_apply,prod_mul_distrib]
  have hc := reserve_trace _ _ _ he ho
  rw [ht,hs,Matrix.mul_smul,trace_smul,vecProj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
    smul_eq_mul, Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at hc
  refine hc.trans ?_
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (pow_nonneg hC n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC (by linarith) n) (norm_nonneg _))

theorem reserve_word_ceiling (u : I → ℂ) (n : ℕ) (E : Sq (Fin n → I))
    (he : E ≤ 1) :
    (star (wordVec u n) ⬝ᵥ (E *ᵥ wordVec u n)).re ≤ (‖star u ⬝ᵥ u‖ + 1) ^ n := by
  have hs := (Matrix.le_iff.mp he).re_dotProduct_nonneg (wordVec u n)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, wordVec_dot] at hs
  have h : (star (wordVec u n) ⬝ᵥ (E *ᵥ wordVec u n)).re ≤ ((star u ⬝ᵥ u)^n).re :=
    sub_nonneg.mp hs
  refine h.trans ((Complex.re_le_norm _).trans ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

theorem reserve_overlap_control (X : Sq I) (hx : X.PosSemidef) (u v : I → ℂ)
    (hu : u ∈ LinearMap.range X.mulVecLin ∨ v ∈ LinearMap.range X.mulVecLin) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (E : Sq (Fin n → I)), E.PosSemidef → E ≤ 1 →
      ‖star (wordVec u n) ⬝ᵥ (E *ᵥ wordVec v n)‖ ^ 2 ≤
        C ^ n * ‖(E * tensorPowerMat X n).trace‖ := by
  rcases hu with h | h
  · obtain ⟨C,hC,hc⟩ := reserve_word_dominance X hx u h
    refine ⟨(‖star v ⬝ᵥ v‖ + 1) * C,by positivity,?_⟩
    intro n E he hle
    apply (psd_cauchy_schwarz he _ _).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul (reserve_word_ceiling v n E hle) (hc n E he) (he.re_dotProduct_nonneg _)
      (by positivity)
  · obtain ⟨C,hC,hc⟩ := reserve_word_dominance X hx v h
    refine ⟨(‖star u ⬝ᵥ u‖ + 1) * C,by positivity,?_⟩
    intro n E he hle
    apply (psd_cauchy_schwarz he _ _).trans
    rw [mul_pow,mul_assoc,mul_comm (star (wordVec v n) ⬝ᵥ (E *ᵥ wordVec v n)).re]
    exact mul_le_mul (reserve_word_ceiling u n E hle) (hc n E he) (he.re_dotProduct_nonneg _)
      (by positivity)

end DirectionalCalibration
