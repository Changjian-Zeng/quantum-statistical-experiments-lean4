import LineMinimum

noncomputable section
namespace SphereCalculus
open SphereMoments Matrix MeasureTheory
open scoped ComplexOrder

variable {D : Type} [Fintype D]

theorem scaled_unit {z : D → ℂ} (n : z ≠ 0) : star (scaledDir z) ⬝ᵥ scaledDir z = 1 := by
  have d := Matrix.dotProduct_star_self_pos_iff.mpr n
  have c : (massSq z : ℂ) = star z ⬝ᵥ z := Complex.ext rfl (Complex.pos_iff.mp d).2
  rw [scaledDir, star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt (mass_pos n).le, ← Complex.coe_smul, smul_eq_mul,
    Complex.ofReal_inv, c, inv_mul_cancel₀ d.ne']

theorem line_scale {B : (D → ℂ) → ℝ} (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (s : QuadraticScale B) (l : LineMean B)
    (z v : D → ℂ) (e : ∀ c : ℂ, z + c • v ≠ 0) :
    Real.log (B z) ≤ ∫ w, Real.log (B (z + w () • v)) ∂directions Unit := by
  let _ := directions_prob Unit
  have n : z ≠ 0 := by simpa using e 0
  let r := (Real.sqrt (massSq z))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (mass_pos n))
  have c (a : ℂ) : r • z + a • (r • v) = r • (z + a • v) := by rw [smul_add, smul_comm a]
  have q : ∀ a : ℂ, r • z + a • (r • v) ≠ 0 :=
    fun a => by rw [c]; exact smul_ne_zero hr.ne' (e a)
  have u := l (r • z) (r • v) (scaled_unit n) q
  have g (y : D → ℂ) (hy : y ≠ 0) :
      Real.log (B (r • y)) = Real.log (r^2) + Real.log (B y) := by
    rw [s r hr, Real.log_mul (pow_ne_zero _ hr.ne') (scale_positive s p hy).ne']
  have a (w : Unit → ℂ) : Real.log (B (r • z + w () • (r • v))) =
      Real.log (r^2) + Real.log (B (z + w () • v)) := by rw [c, g _ (e _)]
  have i : Integrable (fun w : Unit → ℂ => Real.log (B (z + w () • v))) (directions Unit) := by
    have k : Continuous (fun w : Unit → ℂ => B (z + w () • v)) :=
      b.comp (continuous_const.add ((continuous_apply ()).smul continuous_const))
    exact shell_int fun w _ => k.continuousAt.log (scale_positive s p (e (w ()))).ne'
  simp_rw [a] at u
  rw [g z n, integral_add (integrable_const _) i, integral_const, probReal_univ, one_smul] at u
  exact le_of_add_le_add_left u

end SphereCalculus

#print axioms SphereCalculus.scaled_unit
#print axioms SphereCalculus.line_scale
