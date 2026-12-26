import QuantumCommon.PulseWordBilinear

noncomputable section
namespace QuantumCommon
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]

set_option maxHeartbeats 1000000 in
theorem pulse_word_left {Y : ℝ → Matrix κ κ ℂ}
    {W : ℝ → Matrix τ τ ℂ} {D : Matrix τ τ ℂ}
    (hy : Y 0 = 1) (dy : HasDerivAt Y 0 0) (dw : HasDerivAt W D 0)
    (hd : Dᴴ = -D) :
    HasDerivAt (fun t : ℝ => (Y t ⊗ₖ W t)ᴴ) (-((1 : Matrix κ κ ℂ) ⊗ₖ D)) 0 := by
  have hn : ((1 : Matrix κ κ ℂ) ⊗ₖ (-D)) = -((1 : Matrix κ κ ℂ) ⊗ₖ D) := by
    ext ⟨i,j⟩ ⟨l,r⟩
    simp only [Matrix.kronecker_apply, Matrix.neg_apply, mul_neg]
  have ht : HasDerivAt (fun t => Y t ⊗ₖ W t) ((1 : Matrix κ κ ℂ) ⊗ₖ D) 0 := by
    simpa only [zero_kronecker,zero_add,hy] using pulse_word_deriv_tensor dy dw
  have he := ht.star
  simp only [star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one,hd,hn] at he
  simpa only [conjTranspose_kronecker] using he

set_option maxHeartbeats 1800000 in
theorem pulse_word_axis
    {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}
    {W : ℝ → Matrix τ τ ℂ} {D : Matrix τ τ ℂ}
    (hx : X 0 = 1) (hy : Y 0 = 1) (hw : W 0 = 1)
    (dx : HasDerivAt X 0 0) (dy : HasDerivAt Y 0 0) (dw : HasDerivAt W D 0)
    (hd : Dᴴ = -D) (K : Matrix (κ × τ) (ι × τ) ℂ)
    (S : Matrix (ι × τ) (ι × τ) ℂ) :
    HasDerivAt (fun t : ℝ => (Y t ⊗ₖ W t)ᴴ * K * (X t ⊗ₖ W t) * S)
      ((K * ((1 : Matrix ι ι ℂ) ⊗ₖ D) - ((1 : Matrix κ κ ℂ) ⊗ₖ D) * K) * S) 0 := by
  have hx' : HasDerivAt (fun t => X t ⊗ₖ W t) ((1 : Matrix ι ι ℂ) ⊗ₖ D) 0 := by
    simpa only [zero_kronecker,zero_add,hx] using pulse_word_deriv_tensor dx dw
  have hy' := pulse_word_left hy dy dw hd
  have hk : HasDerivAt (fun t : ℝ => (Y t ⊗ₖ W t)ᴴ * K)
      (-(((1 : Matrix κ κ ℂ) ⊗ₖ D) * K)) 0 := by
    simpa only [Matrix.neg_mul,Matrix.mul_zero,add_zero] using
      pulse_word_deriv_mul hy' (hasDerivAt_const (0:ℝ) K)
  have ht : HasDerivAt (fun t : ℝ => (Y t ⊗ₖ W t)ᴴ * K * (X t ⊗ₖ W t))
      (K * ((1 : Matrix ι ι ℂ) ⊗ₖ D) - ((1 : Matrix κ κ ℂ) ⊗ₖ D) * K) 0 := by
    rw [sub_eq_add_neg, add_comm]
    simpa only [hx,hy,hw,one_kronecker_one,conjTranspose_one,Matrix.mul_one,Matrix.one_mul]
      using pulse_word_deriv_mul hk hx'
  simpa only [Matrix.mul_zero, add_zero] using
    pulse_word_deriv_mul ht (hasDerivAt_const (0:ℝ) S)

end QuantumCommon
