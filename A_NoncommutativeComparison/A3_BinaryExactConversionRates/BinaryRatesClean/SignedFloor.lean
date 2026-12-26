import RayTensor
import RayTraceBound

noncomputable section
namespace RayForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {J : Matrix E D ℂ}

theorem gram_swap {r : ℝ} (hr : 0 ≤ r) (h : J * Jᴴ ≤ r • (1 : Sq E)) :
    Jᴴ * J ≤ r • (1 : Sq D) := by
  rcases hr.eq_or_lt with eq|pos
  · rw [← eq,zero_smul] at h ⊢
    have hz := le_antisymm h (Matrix.posSemidef_self_mul_conjTranspose J).nonneg
    have z : Jᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by
      rw [conjTranspose_conjTranspose,hz,trace_zero])
    rw [z,Matrix.zero_mul]
  have h₁ := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same J
  have h₂ := Matrix.posSemidef_conjTranspose_mul_self (r • (1 : Sq D) - Jᴴ * J)
  have p : (r • (r • (1 : Sq D) - Jᴴ * J)).PosSemidef := by
    convert h₁.add h₂ using 1
    simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,
      conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,smul_sub]
    abel
  have e := p.smul (inv_pos.mpr pos).le
  rwa [inv_smul_smul₀ pos.ne',← Matrix.le_iff] at e

theorem signed_floor {A : Sq D} {B : Sq E} {x y b s : ℝ}
    (hx : 0 < x) (hy : 0 < y) (lo : x • (1:Sq D) ≤ A) (hi : B ≤ y • (1:Sq E))
    (least : ∀ r : ℝ, Jᴴ * J ≤ r • (1:Sq D) → b ≤ r)
    (hs : 0 ≤ s) (le : J * A * Jᴴ ≤ s • B) : (x/y)*b ≤ s := by
  have a := (Matrix.le_iff.mp lo).mul_mul_conjTranspose_same J
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul] at a
  have t := smul_le_smul_of_nonneg_left
    ((a.trans le).trans (smul_le_smul_of_nonneg_left hi hs)) (inv_pos.mpr hx).le
  rw [inv_smul_smul₀ hx.ne',smul_smul s,smul_smul,← div_eq_inv_mul] at t
  have e := least _ (gram_swap (by positivity) t)
  rw [div_mul_eq_mul_div,div_le_iff₀ hy,mul_comm x]
  exact (le_div_iff₀ hx).mp e

end RayForms
#print axioms RayForms.gram_swap
#print axioms RayForms.signed_floor
