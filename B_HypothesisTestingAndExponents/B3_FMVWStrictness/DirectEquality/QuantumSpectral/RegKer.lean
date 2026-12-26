import QuantumSpectral.RegKerCenter

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

theorem reg_tilt_ratio_lim (px : X.PosSemidef) (ps : S.PosSemidef) (le : X ≤ S)
    (c : ℝ) {e : ℕ → ℝ} (pe : ∀ i, 0 < e i) (ze : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => tilt (S+e i • 1) (X+(c*e i) • 1) 1) atTop
      (𝓝 (tilt S X 1 + c • (1 - supportProj S))) := by
  have a := reg_supported_lim ps (-1/2) (fun i => (pe i).le) ze
  have k : Continuous (fun R : Space d => R * (X - c • S) * Rᴴ + c • (1 : Space d)) := by
    fun_prop
  have eq : tilt S X 1 + c • (1 - supportProj S) =
      matPosRpow S (-1/2) * (X-c • S) * (matPosRpow S (-1/2))ᴴ + c • (1 : Space d) := by
    rw [(isPSD_matPosRpow ps.isHermitian _).1.eq,
      reg_tilt_center ps c (X := X) (S := S) (M := X) rfl,smul_sub]
    unfold tilt
    abel
  rw [eq]
  apply ((k.tendsto _).comp a).congr
  intro i
  exact (reg_tilt_shift px ps le c (pe i)).symm

theorem reg_tilt_lim (px : X.PosSemidef) (ps : S.PosSemidef) (le : X ≤ S)
    {e : ℕ → ℝ} (pe : ∀ i, 0 < e i) (ze : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => tilt (S + (2*e i) • 1) (X + e i • 1) 1) atTop
      (𝓝 (tilt S X 1 + (1/2:ℝ) • (1 - supportProj S))) := by
  have z : Tendsto (fun i => 2*e i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ze
  have k := reg_tilt_ratio_lim px ps le (1/2) (fun i => mul_pos (by norm_num) (pe i)) z
  simpa only [← mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_mul] using k

end QuantumSpectral

#print axioms QuantumSpectral.reg_tilt_ratio_lim
#print axioms QuantumSpectral.reg_tilt_lim
