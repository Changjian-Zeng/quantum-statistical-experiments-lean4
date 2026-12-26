import DistinctTest
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology FormalMultilinearSeries
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal ENNReal
variable {n : ℕ}

def realDiag : (Fin n → ℝ) →ₐ[ℝ] Mat n :=
  (diagonalAlgHom ℝ).comp (AlgHom.pi
    (fun i => (Algebra.ofId ℝ ℂ).comp (Pi.evalAlgHom ℝ (fun _ : Fin n => ℝ) i)))

def fromDiag (U : unitary (Mat n)) : (Fin n → ℝ) →ₐ[ℝ] Mat n :=
  (((Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toAlgHom).restrictScalars ℝ).comp realDiag

theorem fromDiag_norm (U : unitary (Mat n)) (x : Fin n → ℝ) :
    ‖fromDiag U x‖ = ‖x‖ := by
  change ‖(Unitary.conjStarAlgAut ℂ _ U) (diagReal x)‖ = ‖x‖
  rw [StarAlgEquiv.norm_map, diagReal, l2_opNorm_diagonal]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      by simpa using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa using norm_le_pi_norm (fun i => (x i : ℂ)) i

theorem fromDiag_trace (U : unitary (Mat n)) (x : Fin n → ℝ) :
    (fromDiag U x).trace.re = ∑ i, x i := by
  change (U.val * diagReal x * star U.val).trace.re = _
  rw [trace_mul_cycle, U.property.1, one_mul, diagReal, trace_diagonal, Complex.re_sum]
  simp

theorem fromDiag_spectral {M : Mat n} (h : M.IsHermitian) :
    fromDiag h.eigenvectorUnitary h.eigenvalues = M := h.spectral_theorem.symm

theorem shrink_matrix {M : Mat n} (h : M.PosDef) :
    ∃ r : ℝ, 0 < r ∧ ‖(1 : Mat n) - r • M‖ < 1 := by
  let x := h.isHermitian.eigenvalues
  let U := h.isHermitian.eigenvectorUnitary
  let r := (‖x‖ + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  have e : fromDiag U (1 - r • x) = 1 - r • M := by
    rw [map_sub, map_one, map_smul, fromDiag_spectral]
  rw [← e, fromDiag_norm, pi_norm_lt_iff zero_lt_one]
  intro i
  have a : 0 < x i := h.eigenvalues_pos i
  have b : r * x i < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity : 0 < ‖x‖ + 1), mul_one]
    exact lt_of_le_of_lt ((le_abs_self _).trans (norm_le_pi_norm x i)) (by linarith)
  change ‖(1 : ℝ) - r * x i‖ < 1
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr b)]
  exact sub_lt_self _ (mul_pos hr a)

def harm (k : ℕ) : ℝ := (k : ℝ)⁻¹

theorem harm_analytic {M : Mat n} (h : ‖M‖ < 1) :
    AnalyticAt ℝ (ofScalarsSum harm) M := by
  let p := ofScalars (Mat n) harm
  have b : 1 ≤ p.radius := by
    rw [← ENNReal.coe_one]
    refine p.le_radius_of_bound 1 (fun k => ?_)
    simp only [NNReal.coe_one,one_pow,mul_one]
    by_cases e : k = 0
    · subst k
      rw [show p 0 = 0 from ofScalars_eq_zero_of_scalar_zero _ (by simp [harm])]
      simp
    have a : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    apply (ofScalars_norm_le _ _ k (Nat.pos_of_ne_zero e)).trans
    rw [harm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ a
  apply (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le b)).analyticAt_of_mem
  apply lt_of_lt_of_le _ b
  rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h

end SpectralPairs
