import QuantumCommon.StripTargetAxis
import QuantumCommon.PhaseSupport

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

private theorem strip_adjoint {F : Type} [Fintype F] [DecidableEq F]
    (M : Matrix F F ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hk : Mᴴ * M ≤ ((L^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ)) (x : F → ℂ) :
    waveNorm (Mᴴ *ᵥ x) ≤ L * waveNorm x := by
  let y := Mᴴ *ᵥ x
  rcases (waveNorm_nonneg y).eq_or_lt with he|hp
  · exact he.ge.trans (mul_nonneg hl (waveNorm_nonneg _))
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    waveNorm y * waveNorm y = waveReal x (M *ᵥ y) := by
      rw [← sq, waveNorm_inner, waveReal]
      unfold y
      rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec]
    _ ≤ waveNorm x * (L * waveNorm y) := (wave_real_le _ _).trans
      (mul_le_mul_of_nonneg_left (target_filter_norm M hl hk y) (waveNorm_nonneg _))
    _ = _ := by ring

private theorem strip_two_norm (a b : ℝ) :
    waveNorm ![(a:ℂ),(b:ℂ)] ^ 2 = a^2+b^2 := by
  simp [waveNorm_sq, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem strip_gate_action (x y A B z : ℝ) :
    (targetFilter x y A B)ᴴ *ᵥ ![(1:ℝ),((exp A*z:ℝ):ℂ)] =
    ![((x+y*z:ℝ):ℂ),((exp (-B)*(y-x*z):ℝ):ℂ)] := by
  have he : (exp (-A):ℂ) * (exp A:ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  ext i
  fin_cases i <;>
    simp [targetFilter, targetD, diagonal_mul, mul_diagonal, mulVec, dotProduct,
      Fin.sum_univ_two, spinBits, spinBit, -Complex.ofReal_exp]
  ·
    linear_combination (norm := ring) (y:ℂ)*z * he
  · linear_combination (-(x:ℂ)*z*(exp (-B):ℂ)) * he

theorem strip_gate_support {x y ℓ e μ : ℝ} (hg : bandGate x y ℓ e μ) (z : ℝ) :
    (x+y*z)^2 + exp (-2*μ)*(y-x*z)^2 ≤ exp (-2*(μ*e))*(1+exp (2*(μ*ℓ))*z^2) := by
  have hc := strip_adjoint (targetFilter x y (μ*ℓ) μ) (exp_pos (-(μ*e))).le
    (by rw [sq,← exp_add,show -(μ*e) + -(μ*e) = -2*(μ*e) by ring]; exact hg)
    ![((1:ℝ):ℂ),((exp (μ*ℓ)*z:ℝ):ℂ)]
  have hh := pow_le_pow_left₀ (waveNorm_nonneg _) hc 2
  rw [strip_gate_action,strip_two_norm,mul_pow,mul_pow,strip_two_norm,mul_pow,one_pow,
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul] at hh
  norm_num at hh
  convert hh using 1 <;> ring_nf

end QuantumCommon
