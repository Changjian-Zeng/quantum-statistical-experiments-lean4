import QuantumCommon.PulseReturnSquare

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_recover_smul (V W : Fin r → Matrix κ ι ℂ) (a b : ℂ) :
    pulseInner (a • V) (b • W) = (star a * b) * pulseInner V W := by
  simp only [pulseInner,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem pulse_recover_test_norm (V W : Fin r → Matrix κ ι ℂ)
    {M : ℝ} (hm : 0 < M) (hw : (pulseInner W W).re ≤ M) :
    ‖pulseInner V W‖ ≤ Real.sqrt (M * (pulseInner V V).re) := by
  let z := pulseInner V W
  have h := pulse_inner_square ((M:ℂ) • V) (star z • W)
  have h₀ : 0 ≤ ∑ i, ∑ j, ∑ k,
      Complex.normSq ((star z • W) i j k - ((M:ℂ) • V) i j k) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  rw [h,pulse_recover_smul,pulse_recover_smul,pulse_recover_smul,star_star,
    mul_assoc (star (M:ℂ)) (star z),show pulseInner V W = z by rfl] at h₀
  have hs : star z * z = (‖z‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ext <;> simp only [Complex.star_def,Complex.normSq_apply,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring
  rw [mul_comm z (star z),hs] at h₀
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.mul_im,Complex.ofReal_im,mul_zero,zero_mul,add_zero,sub_zero] at h₀
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ hm
  change M * ‖z‖^2 ≤ _
  linarith only [h₀,mul_le_mul_of_nonneg_left hw (sq_nonneg ‖z‖)]

theorem pulse_recover_scalar (W : Fin r → Matrix κ ι ℂ) :
    (pulseInner W W).re ≤ 1 ↔
      ∀ V, ‖pulseInner V W‖ ≤ Real.sqrt (pulseInner V V).re := by
  constructor
  · intro hw V
    simpa only [one_mul] using pulse_recover_test_norm V W zero_lt_one hw
  · intro h
    have he := (Complex.re_le_norm _).trans (h W)
    by_contra! hn
    have hh := Real.sq_sqrt (zero_le_one.trans hn.le)
    nlinarith

end QuantumCommon
