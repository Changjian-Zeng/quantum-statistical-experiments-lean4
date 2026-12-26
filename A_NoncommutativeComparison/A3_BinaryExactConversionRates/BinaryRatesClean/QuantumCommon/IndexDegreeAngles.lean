import QuantumCommon.IndexDegreeHarmonic

/-! The first and second circular harmonics of a quadratic expression
in the two real weights one plus cosine and one plus sine. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {ι : Type} {A B S T U : Sq ι}

private theorem indexDegree_coords (z : ℂ) :
    (z.re : ℂ) = (z + star z)/2 ∧
    (z.im : ℂ) = -(Complex.I/2) * (z - star z) := by
  constructor <;> apply Complex.ext <;> simp
  ring

theorem indexDegree_linear_angle (ha : A.IsHermitian) (hb : B.IsHermitian) (z : ℂ) :
    (1 + (z.re : ℂ)) • A + (1 + (z.im : ℂ)) • B =
      A + B + z • indexDegree_mode A B + (z • indexDegree_mode A B)ᴴ := by
  obtain ⟨hx,hy⟩ := indexDegree_coords z
  have h : star (1/2 : ℂ) = 1/2 := by simp
  have hi : star Complex.I = -Complex.I := by simp
  simp only [indexDegree_mode,conjTranspose_smul,conjTranspose_sub,ha.eq,hb.eq,h,hi,hx,hy]
  module

theorem indexDegree_quadratic_angle (hs : S.IsHermitian) (ht : T.IsHermitian)
    (hu : U.IsHermitian) {z : ℂ} (hz : ‖z‖ = 1) :
    let C := (3/2 : ℂ) • (S + U) + T
    let F := S - Complex.I • U + ((1-Complex.I)/2) • T
    let G := (1/4 : ℂ) • (S - Complex.I • T - U)
    (1 + (z.re : ℂ))^2 • S +
        ((1 + (z.re : ℂ)) * (1 + (z.im : ℂ))) • T + (1 + (z.im : ℂ))^2 • U =
      C + z • F + (z • F)ᴴ + z^2 • G + (z^2 • G)ᴴ := by
  obtain ⟨hx,hy⟩ := indexDegree_coords z
  have h : star (1/4 : ℂ) = 1/4 := by simp
  have hi : star Complex.I = -Complex.I := by simp
  have hj : star ((1-Complex.I)/2) = (1+Complex.I)/2 := by simp
  simp only [conjTranspose_smul,conjTranspose_sub,conjTranspose_add,
    hs.eq,ht.eq,hu.eq,h,hi,hj,hx,hy,star_pow]
  have hz' : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq,hz'] <;> ring_nf
  rw [hz']
  ring

end QuantumCommon
