import QuantumCommon.MeanBlockQubit
import QuantumCommon.MeanDualLoss

/-! Every faithful nonorthogonal two-label preparation in this family
strictly loses fidelity distinguishability, even when 2uv ≤ 4/5. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {u v : ℝ}

theorem mean_output_qubit_id (u v : ℝ) :
    let A := meanOutput u v (4/5)
    let B := meanOutput u v (1/5)
    A.det = B.det ∧ (A*B).trace + 2*A.det =
      ((16/25 * (u^2+v^2)^2 + 9/25*(2*u*v)^2 : ℝ) : ℂ) := by
  dsimp only
  rw [mean_output_entries,mean_output_entries]
  constructor <;>
    simp [det_fin_two,Matrix.trace,Fin.sum_univ_two] <;> ring

theorem mean_output_fidelity (hv : 0 < v) (hu : v < u) (he : u^2+v^2 = 1) :
    rootFidelity (meanOutput u v (4/5)) (meanOutput u v (1/5)) ^ 2 =
      16/25 + 9/25*(2*u*v)^2 := by
  have ha := (mean_frame_output hv hu he
    (show (4/5:ℝ) ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num)).1.posSemidef
  have hb := (mean_frame_output hv hu he
    (show (1/5:ℝ) ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num)).1.posSemidef
  obtain ⟨hd,hg⟩ := mean_output_qubit_id u v
  rw [mean_qubit_fidelity ha hb,← hd,← sq,Real.sqrt_sq (Complex.nonneg_iff.mp ha.det_nonneg).1]
  rw [he] at hg
  have hf := congrArg Complex.re hg
  rw [Complex.ofReal_re] at hf
  simpa using hf

theorem mean_output_fidelity_strict (hv : 0 < v) (hu : v < u) (he : u^2+v^2 = 1) :
    rootFidelity (meanOutput u v (4/5)) (meanOutput u v (1/5)) ∈
      Set.Ioo (4/5:ℝ) 1 := by
  have h := mean_output_fidelity hv hu he
  have hp : 0 < 2*u*v := by have := hv.trans hu; positivity
  have hq : 2*u*v < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  have hk := rootFidelity_nonneg (meanOutput u v (4/5)) (meanOutput u v (1/5))
  constructor
  · nlinarith [sq_pos_of_pos hp]
  · nlinarith [mul_lt_mul_of_pos_left hq hp]

end QuantumCommon