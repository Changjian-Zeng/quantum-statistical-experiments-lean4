import QuantumCommon.ArcIdentity

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}

theorem arc_shift_closed (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r) (hr' : r < 1/2) :
    spinDiv z p = spinDiv z r + log (1-r) - log (1-p) + z * (spinSlope p - spinSlope r) := by
  rcases hz.eq_or_lt with h|h
  · subst z
    simp only [spinDiv,zero_mul,sub_zero,one_mul,zero_add,add_zero,one_div,log_inv]
    ring
  exact arc_div_shift h (by linarith) hp (by linarith) hr (by linarith)

theorem arc_div_closed (hz : 0 ≤ z) (hz' : z ≤ 1/2) (hr : 0 < r) (hr' : r < 1/2) :
    (z-r)^2/4 ≤ spinDiv z r := by
  rcases hz.eq_or_lt with h|h
  · subst z
    simp only [spinDiv,zero_mul,sub_zero,one_mul,zero_add,one_div,log_inv]
    nlinarith [log_le_sub_one_of_pos (show 0 < 1-r by linarith)]
  exact arc_div h (by linarith) hr (by linarith)

def arcField (p z : ℝ) (i : ℂ) : ℝ :=
  spinDiv z p + (1-2*z)*spinSlope p*Complex.normSq i

theorem arc_complex {I J : ℂ} (h : arcTie p q c s u v ℓ a b r)
    (hi : Complex.normSq I + Complex.normSq J = 1) :
    ℓ*Complex.normSq I + Complex.normSq (s*J-c*I) =
      targetRoot s ℓ + (a+b)*spinSlope r * Complex.normSq (u*J-v*I) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hf⟩ := h
  have hh := hf I.re J.re
  have ht := hf I.im J.im
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hi ⊢
  linear_combination hh + ht + targetRoot s ℓ * hi

set_option maxHeartbeats 1000000 in
theorem arc_complex_identity {I J : ℂ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hi : Complex.normSq I + Complex.normSq J = 1) :
    a * arcField p z I + b * arcField q z (s*J-c*I) =
    (a+b) * (bandLevel p q s a b r ℓ + arcField r z (u*J-v*I)) := by
  have hg := arc_complex h hi
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',h₁,h₂,h₃,_,_⟩ := h
  unfold arcField bandLevel
  rw [arc_shift_closed hz hz' hp hp' hr hr',arc_shift_closed hz hz' hq hq' hr hr',
    mul_add (a+b),mul_div_cancel₀ _ (add_pos ha hb).ne']
  unfold sourceLine
  linear_combination (z+(1-2*z)*Complex.normSq I)*h₁ +
    (z+(1-2*z)*Complex.normSq (s*J-c*I))*h₂ - z*h₃ + (1-2*z)*hg

end QuantumCommon
