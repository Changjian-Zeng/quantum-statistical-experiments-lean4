import QuantumCommon.StripShift

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {V n m w x y t f A l j C c : ℝ} {J : ℝ → ℝ → ℝ}


def stripLoss (C V : ℝ) := C+2*C*V

set_option maxHeartbeats 900000 in
theorem strip_transport (hC : 0 < C) (hr : stripRegular V C c w J)
    (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2*m)
    (hd : n-m ≤ w) (hw : 1 ≤ w) (hv : 0 < V) (hv' : 2/w^2 ≤ V)
    (hA : 0 ≤ A) (hS : 4*V ≤ n/w^3) (hA' : 2*A ≤ n/w^3)
    (hx : stripInner V w (t/n)) (hy : stripInner V w (f/n))
    (hl : 0 ≤ l) (hl' : l ≤ n/w^2/2) (hj : 0 ≤ j) (hj' : j ≤ n/w^2/2) :
    n*J (t/n) (f/n) - m*J ((t-A*w+l)/m) ((f+j)/m) ≤
      stripLoss C V + C/w*(l+j) - c*A := by
  have hw' : 0 < w := by linarith
  obtain ⟨hz,h₁,h₂⟩ := hr
  have h₃ := hz _ _ (strip_inner_zone hx) (strip_inner_zone hy)
  have h₄ : (n-m)*J (t/n) (f/n) ≤ C := by
    calc
      _ ≤ w*(C/w^3) := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hmn)
        |>.trans (mul_le_mul_of_nonneg_right hd (by positivity))
      _ = C/w^2 := by field_simp
      _ ≤ C := div_le_self hC.le (by nlinarith)
  have hf := strip_shift_first hm hn hw hA hA' hx
  have h₅ := strip_shift_zone hm hmn hn hd hw hv hA hS hA' hx hl hl'
  have h₆ : stripZone V w ((f+j)/m) := by
    simpa using strip_shift_zone (A:=0) hm hmn hn hd hw hv le_rfl hS
      (by have hn' := hm.trans_le hmn; rw [mul_zero];positivity) hy hj hj'
  have h₇ := h₁ _ _ _ (strip_inner_zone hx) (strip_inner_zone hy) hf
    (sub_le_self _ (by positivity))
  have h₈ := mul_le_mul_of_nonneg_left h₇ hm.le
  rw [show m*(c/w*(t/n-(t/n-A*w/m)))=c*A by field_simp;ring] at h₈
  obtain ⟨h₉,ha⟩ := strip_coordinate (A:=A) hm hmn hd hx hv' hl
  obtain ⟨h₁₀,hb⟩ := strip_coordinate_y hm hmn hd hy hv' hj
  have h₁₁ := mul_le_mul_of_nonneg_left
    (h₂ _ _ _ _ hf (strip_inner_zone hy) h₅ h₆ h₉ h₁₀) hm.le
  have h₁₂ := mul_le_mul_of_nonneg_left (add_le_add ha hb) (div_pos hC hw').le
  have h₁₃ : C/w*(V*w+l+(V*w+j))=2*C*V+C/w*(l+j) := by field_simp;ring
  rw [h₁₃] at h₁₂
  unfold stripLoss
  linarith only [h₄,h₈,h₁₁,h₁₂]

end QuantumCommon
