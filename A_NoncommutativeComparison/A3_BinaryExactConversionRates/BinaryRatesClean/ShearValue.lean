import ShearChange
import ShearDen
import MixedData

noncomputable section
namespace SphereCalculus
open SphereMoments Matrix

variable {D : Type} [Fintype D] {x y : D → ℂ}

theorem shear_inverse_mass (h : FramePair x y) (a : ℂ) {z : D → ℂ} (u : star z ⬝ᵥ z = 1) :
    massSq (shear x y a (scaledDir (shear x y (-a) z))) = (massSq (shear x y (-a) z))⁻¹ := by
  have v : z ≠ 0 := fun e => by simp [e] at u
  have q := mass_pos (shear_ne h (-a) v)
  have c : shear x y a (shear x y (-a) z) = z := by simpa only [neg_neg] using shear_cancel h (-a) z
  rw [scaledDir, shear_smul, c, mass_sq_smul, inv_pow, Real.sq_sqrt q.le,
    show massSq z = 1 by rw [massSq, u, Complex.one_re], mul_one]

theorem shear_reduce {B : (D → ℂ) → ℝ} (s : QuadraticScale B)
    (p : ∀ v, star v ⬝ᵥ v = 1 → 0 < B v) (h : FramePair x y) (a : ℂ) (n : ℕ)
    {z : D → ℂ} (u : star z ⬝ᵥ z = 1) :
    shearValue B x y n a (scaledDir (shear x y (-a) z)) /
      massSq (shear x y (-a) z) ^ Fintype.card D =
      axisCoord x z ^ n * profile (n + Fintype.card D) (Real.log (B z))
        (massSq (shear x y (-a) z)) := by
  let q := massSq (shear x y (-a) z)
  let t := (Real.sqrt q)⁻¹
  have v : z ≠ 0 := fun e => by simp [e] at u
  have b : 0 < q := mass_pos (shear_ne h (-a) v)
  have d : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr b)
  have c : shear x y a (shear x y (-a) z) = z := by simpa only [neg_neg] using shear_cancel h (-a) z
  have l : t^2 = q⁻¹ := by unfold t; rw [inv_pow, Real.sq_sqrt b.le]
  have j : axisCoord x (t • shear x y (-a) z) = q⁻¹ * axisCoord x z := by
    rw [axisCoord, dotProduct_smul, shear_pair h, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, l, axisCoord]
  change axisCoord x (t • shear x y (-a) z) ^ n *
    Real.log (B (shear x y a (t • shear x y (-a) z))) / q ^ Fintype.card D =
    axisCoord x z ^ n * profile (n + Fintype.card D) (Real.log (B z)) q
  rw [j, shear_smul, c, s t d, l, Real.log_mul (inv_ne_zero b.ne') (p z u).ne',
    Real.log_inv, profile, pow_add, mul_pow]
  ring

end SphereCalculus

#print axioms SphereCalculus.shear_inverse_mass
#print axioms SphereCalculus.shear_reduce
