import QuantumCommon.StripTransport

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {V n m w x y t f A l j C c : ℝ} {J : ℝ → ℝ → ℝ}


def stripSignal (n w e : ℝ) := (√(n/w^3))⁻¹ * exp (-n*e)

theorem strip_signal_pos (hn : 0 < n) (hw : 0 < w) (x : ℝ) :
    0 < stripSignal n w x := by unfold stripSignal;positivity

theorem strip_signal_ratio {E : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (hn : n ≤ 2*m) (hw : 0 < w) (h : n*x-m*y ≤ E) :
    stripSignal m w y ≤ 2*exp E*stripSignal n w x := by
  have hw' := pow_pos hw 3
  have hn' := hm.trans_le hmn
  have hr : (√(m/w^3))⁻¹ ≤ 2*(√(n/w^3))⁻¹ := by
    rw [← one_div,← one_div,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hw'.le
  have he : exp (-m*y) ≤ exp E*exp (-n*x) := by
    rw [← exp_add,exp_le_exp]; linarith
  unfold stripSignal
  apply (mul_le_mul hr he (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

def stripMultiple (V C M B : ℝ) := (2*M*exp (stripLoss C V))/B

theorem strip_multiple_pos {M B : ℝ} (hM : 0 < M) (hB : 0 < B) (C V : ℝ) :
    0 < stripMultiple V C M B := by unfold stripMultiple;positivity

set_option maxHeartbeats 800000 in
theorem strip_ratio {M B X : ℝ} (hC : 0 < C) (hr : stripRegular V C c w J)
    (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2*m)
    (hd : n-m ≤ w) (hw : 1 ≤ w) (hv : 0 < V) (hv' : 2/w^2 ≤ V)
    (hA : 0 ≤ A) (hS : 4*V ≤ n/w^3) (hA' : 2*A ≤ n/w^3)
    (hx : stripInner V w (t/n)) (hy : stripInner V w (f/n))
    (hl : 0 ≤ l) (hl' : l ≤ n/w^2/2) (hj : 0 ≤ j) (hj' : j ≤ n/w^2/2)
    (hM : 0 < M) (hB : 0 < B) (hX : B*stripSignal n w (J (t/n) (f/n)) ≤ X) :
    M*stripSignal m w (J ((t-A*w+l)/m) ((f+j)/m)) ≤
      stripMultiple V C M B * exp (C/w*(l+j) - c*A) * X := by
  have hw' : 0 < w := by linarith
  have he := strip_transport hC hr hm hmn hn hd hw hv hv' hA hS hA' hx hy hl hl' hj hj'
  rw [add_sub_assoc] at he
  have hh := strip_signal_ratio hm hmn hn hw' he
  rw [exp_add] at hh
  apply (mul_le_mul_of_nonneg_left hh hM.le).trans
  have ht := strip_multiple_pos hM hB C V
  apply le_trans _ (mul_le_mul_of_nonneg_left hX
    (mul_pos ht (exp_pos (C/w*(l+j)-c*A))).le)
  unfold stripMultiple
  exact le_of_eq (by field_simp)

end QuantumCommon
