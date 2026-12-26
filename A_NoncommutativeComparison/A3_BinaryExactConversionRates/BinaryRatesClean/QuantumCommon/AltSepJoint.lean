import QuantumCommon.AltBest

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

variable {I G P : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} [TopologicalSpace P]

set_option maxHeartbeats 1500000

/-- A single continuous divided difference suffices at all positive bases,
    including the removable singularity at exponent zero. -/
theorem altSlope_factor {x : ℝ} (hx : 0 < x) (s : ℝ) :
    winSlope x s = Real.log x * winSlope (Real.exp 1) (Real.log x * s) := by
  by_cases hs : s = 0
  · simp [hs, winSlope]
  apply mul_left_cancel₀ hs
  rw [winSlope_mul hx, ← mul_assoc, mul_comm s, winSlope_mul (Real.exp_pos _),
    Real.log_exp, one_mul]

theorem altSlope_joint {x s : P → ℝ} (hx : Continuous x) (hs : Continuous s)
    (hp : ∀ t, 0 < x t) : Continuous fun t => winSlope (x t) (s t) := by
  simp_rw [altSlope_factor (hp _)]
  have hl := hx.log (fun t => (hp t).ne')
  exact hl.mul ((winSlope_cont (Real.exp_pos 1)).comp (hl.mul hs))

omit [DecidableEq I] in
theorem altCurve_joint (u : WinFace X) {d s : P → ℝ}
    (hd : Continuous d) (hs : Continuous s) (hp : ∀ t, 0 < d t) :
    Continuous fun t => altCurve u (d t) (s t) := by
  unfold altCurve binEval
  apply continuous_finsetSum
  intro i _
  exact (altSlope_joint (hd.mul continuous_const) hs (fun t =>
    mul_pos (hp t) (inv_pos.mpr (u.weakPos.eigenvalues_pos i)))).smul continuous_const

omit [DecidableEq I] [DecidableEq G] in
theorem altPath_joint (u : WinFace X) (v : WinFace Y)
    {c s : P → ℝ} {C : P → Sq (u.W × v.W)} (hc : Continuous c) (hs : Continuous s)
    (hC : Continuous C) (hp : ∀ t, 0 < c t) :
    Continuous fun t => altPath u v (c t) (s t) (C t) := by
  have hM := altCurve_joint v (hc.inv₀ (fun t => (hp t).ne')) hs
    (fun t => inv_pos.mpr (hp t))
  have hm (Z : Sq u.W) : Continuous fun t => linearOfChoi (C t) Z := by
    apply continuous_matrix
    intro i j
    change Continuous (fun t => ∑ a, ∑ b, Z a b * C t (a,i) (b,j))
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hC.matrix_elem (a,i) (b,j))
  apply ((altCurve_continuous u one_pos).comp hs).sub
  apply continuous_matrix
  intro i j
  exact (hM.mul (hm (Matrix.single j i 1))).matrix_trace

omit [DecidableEq I] [DecidableEq G] in
theorem altValue_joint (u : WinFace X) (v : WinFace Y)
    {c : P → ℝ} {j : P → AltInterval × AltSphere u.W} {C : P → Sq (u.W × v.W)}
    (hc : Continuous c) (hj : Continuous j) (hC : Continuous C) (hp : ∀ t, 0 < c t) :
    Continuous fun t => altValue (altLine u v (c t)) (j t) (C t) := by
  have he : Continuous fun t => (j t).2.val := continuous_subtype_val.comp hj.snd
  have hM := altPath_joint u v hc (continuous_subtype_val.comp hj.fst) hC hp
  exact Complex.continuous_re.comp (he.star.dotProduct (hM.matrix_mulVec he))

end QuantumCommon

