import Small
import BlockDiagMemory.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {I ι : Type} [Fintype I] [DecidableEq I]

/-- Half the trace norm, defined on all complex square matrices. -/
def halfTrace (M : Sq I) : ℝ := (CFC.abs M).trace.re / 2

theorem halfTrace_sub {X Y : Sq I} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    halfTrace (X - Y) = QCert.traceDist X Y hx hy := by
  let h := hx.sub hy
  rw [halfTrace,CFC.abs_eq_cfc_norm _ h.isSelfAdjoint,h.cfc_eq,
    Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  simp [traceDist]

theorem continuous_halfTrace : Continuous (halfTrace (I:=I)) := by
  have hc : Continuous (CFC.abs : Sq I → Sq I) := CFC.continuous_abs
  unfold halfTrace
  fun_prop

theorem norm_le_twice_halfTrace (M : Sq I) : ‖M‖ ≤ 2 * halfTrace M := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg M)
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [halfTrace,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← CFC.norm_abs (a:=M)]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hn (CFC.abs_nonneg M)).mpr
  simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using
    (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one hp)

/-- For finitely many rows the trace distance tests precisely the
neighborhoods of the matrix family, including singular or repeated rows. -/
theorem trace_neighborhood [Fintype ι] (Y : ι → Sq I) (P : (ι → Sq I) → Prop) :
    (∃ᶠ Z in 𝓝 Y, P Z) ↔
      ∀ ε : ℝ, 0 < ε → ∃ Z, P Z ∧ ∀ i, halfTrace (Z i - Y i) < ε := by
  constructor
  · intro h ε he
    have g : ∀ᶠ Z in 𝓝 Y, ∀ i, halfTrace (Z i - Y i) < ε := by
      refine eventually_all.mpr fun i => ?_
      have c : Continuous (fun Z : ι → Sq I => halfTrace (Z i - Y i)) :=
        continuous_halfTrace.comp ((continuous_apply i).sub continuous_const)
      apply c.continuousAt.eventually (gt_mem_nhds _)
      simpa [halfTrace] using he
    exact (h.and_eventually g).exists
  · intro h bad
    obtain ⟨ε,he,g⟩ := Metric.eventually_nhds_iff.mp bad
    obtain ⟨Z,hz,ht⟩ := h (ε / 2) (by positivity)
    refine g (y:=Z) ?_ hz
    refine (dist_pi_lt_iff he).mpr fun i => ?_
    rw [dist_eq_norm]
    exact (norm_le_twice_halfTrace _).trans_lt (by linarith [ht i])

end QuantumCommon
