import WordSource

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [Fintype O] {Z : Sq I} {X : Sq O}
    {V : Matrix I O ℂ} {m : ℝ}

theorem rect_eval_left {U : Type} [Fintype U] {v : U → ℝ} {E : U → Sq I}
    (h : AtSpectrum Z v E) (hm : 0 < m) (he : Z * V = (m : ℂ) • V) (t : ℝ) :
    atAngleEval v E t * V = ((m ^ (t/2) : ℝ) : ℂ) • V := by
  have a := congrArg (fun A => A * V) h.support
  rw [Matrix.mul_assoc, he, Matrix.mul_smul] at a
  have b : (∑ j, E j) * V = V :=
    smul_right_injective _ (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne') a
  conv_rhs => rw [← b, Matrix.sum_mul, Finset.smul_sum]
  rw [atAngleEval, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul]
  by_cases e : E j * V = 0
  · rw [e, smul_zero, smul_zero]
  have c := congrArg (fun Y : Matrix I O ℂ => E j * Y) he
  rw [← Matrix.mul_assoc, h.eigR, Matrix.smul_mul, Matrix.mul_smul] at c
  rw [show v j = m from Complex.ofReal_injective (smul_left_injective ℂ e c)]

theorem scaled_power (hz : Z.PosSemidef) (hx : X.PosSemidef) (hm : 0 < m)
    (he : Z * V = (m : ℂ) • (V * X)) (s : ℝ) :
    V * atAnglePower X (-2*s) = (m^s : ℝ) • (atAnglePower Z (-2*s) * V) := by
  classical
  obtain ⟨U, fu, a, E, h⟩ := atAngle_spectrum hz
  obtain ⟨T, ft, b, S, k⟩ := atAngle_spectrum hx
  have r (t : ℝ) : atAngleEval a E t * V = atAngleEval a E t * (V * ∑ j, S j) := by
    rw [spectrum_support k, ← support_pull hz.1 hx.1 hm he, ← Matrix.mul_assoc,
      h.eval_support_right (binFlagProj_effect Z).1.1 (binFlagProj_fix Z)]
  rw [k.power hx, h.power hz, r]
  conv_lhs => rw [atAngleEval, Matrix.mul_sum]
  conv_rhs => rw [Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Z * (V * S j) = ((m * b j : ℝ) : ℂ) • (V * S j) := by
    rw [← Matrix.mul_assoc, he, Matrix.smul_mul, Matrix.mul_assoc, k.eig,
      Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  have p : m ^ s * (m * b j) ^ (-s) = b j ^ (-s) := by
    rw [Real.mul_rpow hm.le (k.pos j).le, ← mul_assoc, ← Real.rpow_add hm,
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [Matrix.mul_smul, rect_eval_left h (mul_pos hm (k.pos j)) e, Complex.coe_smul,
    Complex.coe_smul, smul_smul, show -2*s/2 = -s by ring, p]

end WordFixed

#print axioms WordFixed.rect_eval_left
#print axioms WordFixed.scaled_power
