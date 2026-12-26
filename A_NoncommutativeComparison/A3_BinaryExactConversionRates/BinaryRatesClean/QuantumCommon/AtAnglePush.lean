import QuantumCommon.AtAngleMass
import QuantumCommon.AtForwardColumn
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]

def atAnglePush (T : CPTPMap I O) (W : Matrix I J ℂ) :
    Matrix O (Fin T.krausLen × J) ℂ :=
  Matrix.of fun a b => (T.kraus b.1 * W) a b.2

theorem atAngle_push (T : CPTPMap I O) (W V : Matrix I J ℂ) :
    atAnglePush T W * (atAnglePush T V)ᴴ = T.apply (W * Vᴴ) := by
  have e : T.apply (W * Vᴴ) = ∑ j, (T.kraus j * W) * (T.kraus j * V)ᴴ := by
    simp only [CPTPMap.apply, CPMap.apply, conjTranspose_mul, Matrix.mul_assoc]
  rw [e]
  ext a b : 1
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, atAnglePush, Matrix.of_apply]

theorem atAngle_push_trace (T : CPTPMap I O) (W V : Matrix I J ℂ) :
    ((atAnglePush T V)ᴴ * atAnglePush T W).trace = (Vᴴ * W).trace := by
  rw [trace_mul_comm, atAngle_push, T.apply_trace, trace_mul_comm]

theorem atAngle_norm_push (T : CPTPMap I O) (W V : Matrix I J ℂ)
    {r : ℝ} (hr : 0 < r) :
    (((Real.sqrt r:ℂ)⁻¹) • atAnglePush T W) *
      (((Real.sqrt r:ℂ)⁻¹) • atAnglePush T V)ᴴ = ((r:ℂ)⁻¹) • T.apply (W*Vᴴ) := by
  have he : (Real.sqrt r:ℂ)^2 = r := by exact_mod_cast Real.sq_sqrt hr.le
  rw [conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, inv_pow, he, atAngle_push]

theorem atAngle_push_mono (T : CPTPMap I O) {A B : Sq I} (h : A ≤ B) :
    T.apply A ≤ T.apply B := by
  have e := T.apply_posSemidef (sub_nonneg.mpr h).posSemidef
  rw [T.apply_sub] at e
  exact sub_nonneg.mp e.nonneg

theorem atAngle_purify {X : Fin 2 → Sq I} {Y : Fin 2 → Sq O}
    (W : Fin 2 → Matrix I J ℂ) (l : Fin 2 → ℝ) {r t : ℝ} (hr : 0 < r)
    (hw : ∀ i, ((W i)ᴴ * W i).trace = (r:ℂ))
    (hc : ((W 0)ᴴ * W 1).trace = (r:ℂ) * (t:ℂ))
    (hl : ∀ i, (l i:ℂ) • (W i * (W i)ᴴ) ≤ X i) (he : Exact X Y) :
    ∃ (H : Type) (_ : Fintype H) (U : Fin 2 → Matrix O H ℂ),
      (∀ i, (U i * (U i)ᴴ).trace = 1) ∧
      (∀ i, ((r * l i : ℝ):ℂ) • (U i * (U i)ᴴ) ≤ Y i) ∧
      ((U 0)ᴴ * U 1).trace = (t:ℂ) := by
  obtain ⟨T,hT⟩ := he
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨Fin T.krausLen × J,inferInstance,
    fun i => ((Real.sqrt r:ℂ)⁻¹) • atAnglePush T (W i), fun i => ?_,fun i => ?_,?_⟩
  · rw [atAngle_norm_push T _ _ hr, trace_smul, T.apply_trace, trace_mul_comm, hw,
      smul_eq_mul,inv_mul_cancel₀ hn]
  · have e := atAngle_push_mono T (hl i)
    rw [T.apply_smul, hT] at e
    rw [atAngle_norm_push T _ _ hr, Complex.ofReal_mul, mul_comm, smul_smul,
      mul_assoc, mul_inv_cancel₀ hn, mul_one]
    exact e
  · rw [trace_mul_comm,atAngle_norm_push T _ _ hr,trace_smul,T.apply_trace,trace_mul_comm,
      hc,smul_eq_mul,inv_mul_cancel_left₀ hn]

end QuantumCommon
