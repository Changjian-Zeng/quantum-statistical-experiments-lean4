import LayerChoice

noncomputable section
namespace NearForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {D E J : Type} [Fintype D] [Fintype J]
    {A : Sq D} {B : Sq E}

def arcAverage (U : J → Matrix E D ℂ) : Matrix E D ℂ :=
  (Fintype.card J : ℂ)⁻¹ • ∑ i, U i

theorem arc_average [Nonempty J] (U : J → Matrix E D ℂ) (hA : A.PosSemidef)
    (h : ∀ i, U i * A * (U i)ᴴ ≤ B) :
    arcAverage U * A * (arcAverage U)ᴴ ≤ B := by
  let M := arcAverage U
  have hn : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have total : (∑ i, U i) = (Fintype.card J : ℝ) • M := by
    unfold M
    rw [← Complex.coe_smul,Complex.ofReal_natCast,arcAverage,smul_inv_smul₀ hc]
  have step (i : J) : U i * A * Mᴴ + M * A * (U i)ᴴ - M * A * Mᴴ ≤ B := by
    refine le_trans (b := U i * A * (U i)ᴴ) ?_ (h i)
    have a := hA.mul_mul_conjTranspose_same (U i - M)
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub] at a
    apply Matrix.le_iff.mpr
    convert a using 1
    abel
  have q := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.sum_mul,
    ← Matrix.mul_sum,← conjTranspose_sum,total,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,add_sub_cancel_right] at q
  have a := (Matrix.le_iff.mp q).smul (inv_pos.mpr hn).le
  rw [smul_sub,inv_smul_smul₀ hn.ne',inv_smul_smul₀ hn.ne'] at a
  exact Matrix.le_iff.mpr a

theorem arc_scale (U : Matrix E D ℂ) (c : ℂ) (h : U * A * Uᴴ ≤ B) :
    (c • U) * A * (c • U)ᴴ ≤ (‖c‖^2 : ℝ) • B := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.coe_smul]
  apply Matrix.le_iff.mpr
  rw [← smul_sub]
  exact (Matrix.le_iff.mp h).smul (sq_nonneg _)

theorem arc_unit (U : Matrix E D ℂ) (c : ℂ) (hc : ‖c‖ = 1) (h : U * A * Uᴴ ≤ B) :
    (c • U) * A * (c • U)ᴴ ≤ B := by
  simpa only [hc,one_pow,one_smul] using arc_scale U c h

end NearForms
#print axioms NearForms.arcAverage
#print axioms NearForms.arc_average
#print axioms NearForms.arc_scale
#print axioms NearForms.arc_unit