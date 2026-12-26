import AxisRoot
import AxisOrder
import AxisLimit

noncomputable section
namespace CircleLimits
open Matrix Filter Topology

theorem axis_phase {D : Type} [Fintype D] [DecidableEq D] {x z : D → ℂ}
    (u : star x ⬝ᵥ x = 1) (p : star x ⬝ᵥ z ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ star (c • x) ⬝ᵥ (c • x) = 1 ∧
      Tendsto (fun t => direction (axial x t) z) atTop (𝓝 (c • x)) := by
  let a := star x ⬝ᵥ z
  let c : ℂ := ‖a‖⁻¹ • a
  have ap : 0 < ‖a‖ := norm_pos_iff.mpr p
  have cp : ‖c‖ = 1 := by
    rw [show c = ‖a‖⁻¹ • a from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ap), inv_mul_cancel₀ ap.ne']
  have q (w : ℂ) : star (w • x) ⬝ᵥ (w • x) = (‖w‖ ^ 2 : ℝ) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, u, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨c, cp, by rw [q, cp, one_pow, Complex.ofReal_one], ?_⟩
  have t : Tendsto (fun s => shifted (axial x s) z) atTop (𝓝 (a • x)) := by
    simpa only [shifted, axial_root u, axis_action, a] using axial_limit x z
  have e : (star (a • x) ⬝ᵥ (a • x)).re = ‖a‖ ^ 2 := by
    rw [q, Complex.ofReal_re]
  have h := normal_limit t (e.symm ▸ pow_pos ap 2)
  rw [e, Real.sqrt_sq ap.le, ← smul_assoc] at h
  exact h

end CircleLimits

#print axioms CircleLimits.axis_phase
