import TestForms

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [Nonempty D] {B : (D → ℂ) → ℝ}

theorem uniform_mass (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (ε : ℝ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : C(D → ℂ, ℂ),
      (∀ z, star z ⬝ᵥ z = 1 → ‖f z‖ ≤ δ) → mass B m f < ε := by
  let g : C(D → ℂ, ℂ) := ContinuousMap.const _ 1
  have l : Tendsto (fun d : ℝ => d ^ 2 * mass B m g) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun d : ℝ => d ^ 2 * mass B m g) := by fun_prop
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ, hd, hδ⟩ := (pos.and (l.eventually (gt_mem_nhds e))).exists
  refine ⟨δ, hd, fun f h => ?_⟩
  have bound : mass B m (δ • g) < ε := by
    rw [mass_smul]
    exact hδ
  refine lt_of_le_of_lt ?_ bound
  apply integral_mono_ae (mass_int b p m f) (mass_int b p m (δ • g))
  filter_upwards [directions_unit D] with z hz
  apply div_le_div_of_nonneg_right _ (pow_nonneg (p z hz).le m)
  change ‖f z‖^2 ≤ ‖δ • (1 : ℂ)‖^2
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hd]
  exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2

theorem point_energy (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) {f : C(D → ℂ, ℂ)} {v : C(D → ℂ, D → ℂ)} {C : ℝ}
    (h : ∀ z, star z ⬝ᵥ z = 1 → ‖f z‖^2 ≤ C * (star (v z) ⬝ᵥ v z).re) :
    mass B m f ≤ C * energy B m v := by
  unfold mass energy
  rw [← integral_const_mul]
  apply integral_mono_ae (mass_int b p m f) ((energy_int b p m v.continuous).const_mul C)
  filter_upwards [directions_unit D] with z hz
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h z hz) (pow_nonneg (p z hz).le m)

end SphereMoments

#print axioms SphereMoments.uniform_mass
#print axioms SphereMoments.point_energy
