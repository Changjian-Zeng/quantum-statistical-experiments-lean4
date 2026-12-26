import QuantumSpectral.TensorMomentEnds
import QuantumSpectral.GroupsRay

/-! A strip of square roots, valid also for singular matrix arguments. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {B D : Space d} {h p : ℝ} {z : ℂ}

def stripRoot (B D : Space d) (p : ℝ) (z : ℂ) : Space d :=
  ray B (z/2) * ray D ((p:ℂ)*(1-z)/2)

theorem strip_coord (z : ℂ) : 2 * (z / 2).re = z.re := by
  simpa only [Complex.div_ofReal_re,Complex.ofReal_ofNat] using
    (show 2 * (z / (↑(2:ℝ):ℂ)).re = z.re by rw [Complex.div_ofReal_re];ring)

theorem strip_dual_coord (z : ℂ) (p : ℝ) :
    2 * ((p:ℂ) * (1-z) / 2).re = p * (1-z.re) := by
  rw [strip_coord,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]

theorem stripRoot_left (pb : B.PosSemidef) (pd : D.PosSemidef)
    (ht : (matPosRpow D p).trace.re ≤ 1) (hz : z.re = 0) :
    sq (stripRoot B D p z) ≤ 1 := by
  apply moment_sq_bound
  · rw [ray_norm_adj pb,strip_coord,hz]
    exact ray_zero_le pb
  · rw [ray_norm pd,strip_dual_coord,hz,sub_zero,mul_one]
    exact ht

theorem stripRoot_right (pb : B.PosSemidef) (pd : D.PosSemidef)
    (p : ℝ) (hz : z.re = 1) :
    stripRoot B D p z * (stripRoot B D p z)ᴴ ≤ B := by
  apply moment_gram_bound
  · rw [ray_norm pb,strip_coord,hz,matPosRpow_one_eq_self (moment_isPSD pb)]
  · rw [ray_norm pd,strip_dual_coord,hz,sub_self,mul_zero]
    exact ray_zero_le pd

theorem stripRoot_real (pb : B.PosSemidef) (pd : D.PosSemidef)
    (_hl : 0 < h) (hr : h < 1) (hp : p = 1 / (1-h)) :
    stripRoot B D p (h:ℂ) * (stripRoot B D p (h:ℂ))ᴴ =
      matPosRpow B (h/2) * D * matPosRpow B (h/2) := by
  have e : p * (1-h) = 1 := by rw [hp,div_mul_cancel₀ _ (sub_pos.mpr hr).ne']
  have a : (h:ℂ)/2 = ((h/2:ℝ):ℂ) := by simp
  unfold stripRoot
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (ray D _),
    ray_norm pd,strip_dual_coord,Complex.ofReal_re,e,matPosRpow_one_eq_self (moment_isPSD pd),
    a,ray_real pb,(isPSD_matPosRpow pb.isHermitian _).1.eq]

end QuantumSpectral

#print axioms QuantumSpectral.stripRoot
#print axioms QuantumSpectral.strip_coord
#print axioms QuantumSpectral.strip_dual_coord
#print axioms QuantumSpectral.stripRoot_left
#print axioms QuantumSpectral.stripRoot_right
#print axioms QuantumSpectral.stripRoot_real
