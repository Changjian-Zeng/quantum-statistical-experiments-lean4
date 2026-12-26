import QuantumSpectral.TensorMomentOrder
import QuantumSpectral.SchattenValues

/-! Quantitative bounds and convergence of the supported terminal score. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter Topology
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M : Space d} {h : ℝ}

theorem moment_score_bounds (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (r : ℝ) (hi : h ∈ Ioo (0:ℝ) 1) :
    terminalScore G M r - (1-h)*(r + Real.log d + Real.log (forwardScale G)) ≤
      interiorScore G M r h ∧
    interiorScore G M r h ≤ terminalScore G M r + (1-h)*(Real.log (supportScale G) - r) := by
  have hp := one_div_pos.mpr (sub_pos.mpr hi.2)
  have pt := tilt_psd pg hm.1 h
  have sp := moment_psd_norm_pos pt hp (tilt_moment_pos pg hm sup h hp)
  have dim : (0:ℝ) < d := by
    by_contra! le
    have zero : d = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le)
    subst d
    have u := hm.2
    simp [Matrix.trace] at u
  have bp := split_tilt_pos pg hm sup 1
  obtain ⟨l,u⟩ := moment_compare_power pg hm.1 hi.2.le
  have lo := Real.log_le_log sp ((moment_norm_bound pt hp).trans
    (mul_le_mul_of_nonneg_left l (Real.rpow_nonneg dim.le _)))
  rw [Real.log_mul (Real.rpow_pos_of_pos dim _).ne'
      (mul_pos bp (Real.rpow_pos_of_pos (forwardScale_pos G) _)).ne',
      Real.log_mul bp.ne' (Real.rpow_pos_of_pos (forwardScale_pos G) _).ne',
      Real.log_rpow dim,Real.log_rpow (forwardScale_pos G),one_div_one_div] at lo
  have up := Real.log_le_log bp (u.trans (mul_le_mul_of_nonneg_right (moment_norm_lower pt hp)
    (Real.rpow_nonneg (supportScale_pos G).le _)))
  rw [Real.log_mul sp.ne' (Real.rpow_pos_of_pos (supportScale_pos G) _).ne',
    Real.log_rpow (supportScale_pos G)] at up
  unfold terminalScore interiorScore
  constructor
  · linarith only [lo]
  · linarith only [up]

theorem moment_score_limit (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (r : ℝ) :
    Tendsto (interiorScore G M r) (𝓝[<] (1:ℝ)) (𝓝 (terminalScore G M r)) := by
  have z : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)) (a := (1:ℝ))))
  have e : ∀ᶠ h in 𝓝[<] (1:ℝ), h ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have lo := (tendsto_const_nhds (x := terminalScore G M r)).sub
    (z.mul_const (r + Real.log d + Real.log (forwardScale G)))
  have up := (tendsto_const_nhds (x := terminalScore G M r)).add
    (z.mul_const (Real.log (supportScale G) - r))
  rw [zero_mul,sub_zero] at lo
  rw [zero_mul,add_zero] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    (e.mono fun _ hi => (moment_score_bounds pg hm sup r hi).1)
    (e.mono fun _ hi => (moment_score_bounds pg hm sup r hi).2)

end QuantumSpectral

#print axioms QuantumSpectral.moment_score_bounds
#print axioms QuantumSpectral.moment_score_limit
