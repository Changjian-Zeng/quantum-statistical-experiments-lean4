import AxisData

noncomputable section
namespace CircleLimits
open Matrix Filter Topology

theorem axial_limit {D : Type} [Fintype D] [DecidableEq D] (x z : D → ℂ) :
    Tendsto (fun t : ℝ => axial x (-t / 2) *ᵥ z) atTop (𝓝 (axis x *ᵥ z)) := by
  have decay : Tendsto (fun t : ℝ => Real.exp (-t / 2)) atTop (𝓝 0) := by
    simp only [neg_div]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos))
  have t := (decay.smul (tendsto_const_nhds (x := (1 - axis x) *ᵥ z))).const_add (axis x *ᵥ z)
  simpa only [axial, add_mulVec, smul_mulVec, zero_smul, add_zero] using t

theorem normal_limit {D : Type} [Fintype D] {v : ℝ → D → ℂ} {w : D → ℂ}
    (t : Tendsto v atTop (𝓝 w)) (p : 0 < (star w ⬝ᵥ w).re) :
    Tendsto (fun s => (Real.sqrt (star (v s) ⬝ᵥ v s).re)⁻¹ • v s)
      atTop (𝓝 ((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ • w)) := by
  have c : Continuous (fun z : D → ℂ => (star z ⬝ᵥ z).re) :=
    Complex.continuous_re.comp (continuous_id.star.dotProduct continuous_id)
  exact (((c.tendsto w).comp t).sqrt.inv₀ (Real.sqrt_pos.mpr p).ne').smul t

end CircleLimits
#print axioms CircleLimits.axial_limit
#print axioms CircleLimits.normal_limit
