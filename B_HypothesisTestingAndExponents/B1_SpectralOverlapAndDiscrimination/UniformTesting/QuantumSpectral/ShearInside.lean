import QuantumSpectral.CircleBarycenter
import QuantumSpectral.ShearInverse
import QuantumSpectral.HarmonicHull
import QuantumSpectral.ShearStates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}


theorem from_polygon {k : ℕ} (hk : 0 < k) (p : Fin k → Circle) {R : ℝ} (hR : R ≤ 1)
    (h : ∀ z : Circle, ∃ w : Fin k → ℝ, Prior w ∧ ∑ i, w i • (p i : ℂ) = R • (z:ℂ)) :
    FixedDom (shearFamily ∘ p) ((shearFactor R)⁻¹ • (1 : Space 2)) := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  apply harmonic_hull shear_positive (fun i => shear_positive (p i)) PosSemidef.one
    (inv_pos.mpr (shearFactor_pos hR)) shear_max
  intro z
  obtain ⟨w,hw,avg⟩ := h z
  exact ⟨w,hw,shear_inverse p w hw z hR avg⟩

theorem state_scaled {k : ℕ} (p : Fin k → Circle) (t : ℝ) :
    FixedDom (shearState ∘ p) (((2/3:ℝ)*t) • white) ↔
    FixedDom (shearFamily ∘ p) (t • (1 : Space 2)) := by
  rw [mul_comm, ← smul_smul, shear_critical,smul_comm t]
  unfold FixedDom
  exact exists_congr fun w => and_congr_right fun _ =>
    forall_congr' fun n => mixed_scale (shearFamily ∘ p) (t • (1 : Space 2))
      (by norm_num : (0:ℝ) < 1/3) n w

def gridRatio (k : ℕ) : ℝ := (shearFactor (Real.cos (Real.pi / k)))⁻¹

theorem grid_gap (k : ℕ) :
    1 - gridRatio k ≤ (1 + Real.sqrt 2) * Real.pi^2 / (2 * k^2) := by
  let x := Real.pi / k
  let q := shearFactor (Real.cos x)
  have hq : 1 ≤ q := shearFactor_one (Real.cos_le_one _)
  have hp := one_pos.trans_le hq
  change 1-q⁻¹ ≤ _
  calc
    _ ≤ q-1 := by
      have b : 2 - q ≤ q⁻¹ := by
        rw [← one_div,le_div_iff₀ hp]
        nlinarith [sq_nonneg (q-1)]
      linarith only [b]
    _ = (1+Real.sqrt 2) * (1-Real.cos x) := by unfold q shearFactor; ring
    _ ≤ (1+Real.sqrt 2) * (x^2/2) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]) (by positivity)
    _ = _ := by unfold x; rw [div_pow]; ring

theorem grid_upper {k : ℕ} (hk : 2 ≤ k) :
    0 < gridRatio k ∧
    1-gridRatio k ≤ (1+Real.sqrt 2)*Real.pi^2/(2*k^2) ∧
    ∃ p : Fin k → Circle,
      FixedDom (shearFamily ∘ p) (gridRatio k • (1:Space 2)) ∧
      FixedDom (shearState ∘ p) (((2/3:ℝ)*gridRatio k) • white) := by
  obtain ⟨p,h⟩ := circle_barycenter k hk
  have dom := from_polygon (show 0 < k by omega) p (Real.cos_le_one _) h
  exact ⟨inv_pos.mpr (shearFactor_pos (Real.cos_le_one _)),grid_gap k,p,dom,
    (state_scaled p _).mpr dom⟩

end QuantumSpectral