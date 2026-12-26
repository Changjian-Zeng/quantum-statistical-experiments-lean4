import MatrixArguments
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology FormalMultilinearSeries
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal ENNReal
variable {n : ℕ}

theorem harm_scalar (x : ℝ) (h : |1 - x| < 1) :
    HasSum (fun k : ℕ => harm k • (1 - x) ^ k) (-Real.log x) := by
  have t := Real.hasSum_pow_div_log_of_abs_lt_one h
  rw [sub_sub_cancel] at t
  have a : HasSum (fun k : ℕ => harm (k + 1) • (1 - x) ^ (k+1)) (-Real.log x) := by
    simpa [harm, div_eq_inv_mul] using t
  simpa [harm] using (hasSum_nat_add_iff (f := fun k : ℕ => harm k • (1 - x) ^ k) 1).mp a

theorem harm_diag (x : Fin n → ℝ) (h : ‖1 - x‖ < 1) (U : unitary (Mat n)) :
    ofScalarsSum harm (1 - fromDiag U x) = fromDiag U (fun i => -Real.log (x i)) := by
  have t : HasSum (fun k : ℕ => harm k • (1 - x) ^ k) (fun i => -Real.log (x i)) := by
    apply Pi.hasSum.mpr
    intro i
    exact harm_scalar (x i) ((pi_norm_lt_iff zero_lt_one).mp h i)
  have a := t.map (fromDiag U) (fromDiag U).toLinearMap.continuous_of_finiteDimensional
  rw [ofScalars_sum_eq]
  apply HasSum.tsum_eq
  simpa only [Function.comp_def, map_smul, map_pow, map_sub, map_one] using a

theorem exp_diag (U : unitary (Mat n)) (x : Fin n → ℝ) :
    NormedSpace.exp (fromDiag U x) = fromDiag U (fun i => Real.exp (x i)) := by
  rw [← NormedSpace.map_exp (fromDiag U) (fromDiag U).toLinearMap.continuous_of_finiteDimensional]
  congr 1
  ext i
  exact NormedSpace.map_exp (Pi.evalAlgHom ℝ (fun _ : Fin n => ℝ) i) (continuous_apply i) x |>.trans
    (congrFun Real.exp_eq_exp_ℝ (x i)).symm

def localTrace (r u : ℝ) (M : Mat n) : ℝ :=
  (NormedSpace.exp ((-u) • ofScalarsSum harm (1 - r • M))).trace.re / r ^ u

theorem localTrace_eq {M : Mat n} (h : M.PosDef) {r : ℝ} (hr : 0 < r) (u : ℝ)
    (e : ‖1 - r • M‖ < 1) :
    localTrace r u M = ∑ i, h.isHermitian.eigenvalues i ^ u := by
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  have a : fromDiag U (r • x) = r • M := by rw [map_smul, fromDiag_spectral]
  have b : ‖1 - r • x‖ < 1 := by
    rw [← fromDiag_norm U, map_sub, map_one, a]
    exact e
  rw [localTrace, ← a, harm_diag _ b, ← map_smul, exp_diag, fromDiag_trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change Real.exp ((-u) * -Real.log (r * x i)) / r ^ u = x i ^ u
  have hx : 0 < x i := h.eigenvalues_pos i
  rw [neg_mul_neg, mul_comm u, ← Real.rpow_def_of_pos (mul_pos hr hx),
    Real.mul_rpow hr.le hx.le, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr u).ne']

end SpectralPairs

