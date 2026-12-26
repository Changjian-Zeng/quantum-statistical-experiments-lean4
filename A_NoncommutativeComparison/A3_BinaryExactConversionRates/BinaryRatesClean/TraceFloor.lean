import TraceImage
import ArcResult

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge ExteriorPowers
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 700000

theorem trace_floor {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {M : Sq (I × O)} (h : M.IsHermitian) (hd : 0 < Fintype.card I) {b : ℝ}
    (p : ∀ C ∈ traceDomain I O, b < (M * C).trace.re) :
    ∃ x : ℝ, b < x * Fintype.card I ∧ (M - (x : ℂ) • (1 : Sq (I × O))).PosSemidef := by
  have d : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr hd
  rcases isEmpty_or_nonempty (I × O) with em | ne
  · refine ⟨b / Fintype.card I + 1, (div_lt_iff₀ d).mp (lt_add_one _), ?_⟩
    exact (Subsingleton.elim (0 : Sq (I × O)) _ : (0 : Sq (I × O)) =
      M - ((b / Fintype.card I + 1 : ℝ) : ℂ) • (1 : Sq (I × O))) ▸ Matrix.PosSemidef.zero
  obtain ⟨P, proj, t, e⟩ := eigen_projection h
  obtain ⟨j, _, lo⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  have hp (i) := atAngle_proj_pos (proj.herm i) (proj.idem i)
  refine ⟨h.eigenvalues j, ?_, ?_⟩
  · have tr : (P j).trace = 1 :=
      Complex.ext (t j) (Complex.nonneg_iff.mp (hp j).trace_nonneg).2.symm
    have dom : (Fintype.card I : ℝ) • P j ∈ traceDomain I O := by
      refine ⟨(hp j).smul d.le, ?_⟩
      rw [Matrix.trace_smul, tr, ← Complex.coe_smul, smul_eq_mul, mul_one, Complex.ofReal_natCast]
    have ev := (eval_pair proj h.eigenvalues j).2
    rw [e] at ev
    have z := p _ dom
    rw [Matrix.mul_smul, ev, Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re,
      Complex.smul_re, smul_eq_mul, smul_eq_mul, t, mul_one, mul_comm] at z
    exact z
  · have r := Matrix.posSemidef_sum Finset.univ fun i hi =>
      (hp i).smul (sub_nonneg.mpr (lo i hi))
    rw [binEval] at e
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, proj.total, e] at r
    rw [Complex.coe_smul]
    exact r

end ArcOrder
#print axioms ArcOrder.trace_floor
