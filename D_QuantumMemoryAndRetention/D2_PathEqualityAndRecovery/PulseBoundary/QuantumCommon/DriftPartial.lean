import QuantumCommon.DriftUniform
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace QuantumCommon

def driftPartial (G : ℝ × ℝ × ℝ → ℝ) (v x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ G x v

variable {G : ℝ × ℝ × ℝ → ℝ} {t f z : ℝ}

theorem drift_partial_z (h : DifferentiableAt ℝ G (t,f,z)) :
    HasDerivAt (fun a => G (t,f,a)) (driftPartial G (0,0,1) (t,f,z)) z :=
  h.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z t).prodMk ((hasDerivAt_const z f).prodMk (hasDerivAt_id' z)))

theorem drift_partial_t (h : DifferentiableAt ℝ G (t,f,z)) :
    HasDerivAt (fun a => G (a,f,z)) (driftPartial G (1,0,0) (t,f,z)) t :=
  h.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk ((hasDerivAt_const t f).prodMk (hasDerivAt_const t z)))

theorem drift_partial_f (h : DifferentiableAt ℝ G (t,f,z)) :
    HasDerivAt (fun a => G (t,a,z)) (driftPartial G (0,1,0) (t,f,z)) f :=
  h.hasFDerivAt.comp_hasDerivAt f
    ((hasDerivAt_const f t).prodMk ((hasDerivAt_id' f).prodMk (hasDerivAt_const f z)))

theorem drift_partial_smooth {x : ℝ × ℝ × ℝ} (v : ℝ × ℝ × ℝ)
    (h : ContDiffAt ℝ 2 G x) :
    ContDiffAt ℝ 1 (driftPartial G v) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ G) x := h.fderiv_right (by norm_num)
  exact hd.clm_apply (contDiffAt_const (c := v))

theorem drift_partial_continuous {x : ℝ × ℝ × ℝ} (v : ℝ × ℝ × ℝ)
    (h : ContDiffAt ℝ 1 G x) :
    ContinuousAt (driftPartial G v) x := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ G) x := h.fderiv_right (by norm_num)
  exact (hd.clm_apply (contDiffAt_const (c := v))).continuousAt

end QuantumCommon
