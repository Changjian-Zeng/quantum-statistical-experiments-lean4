import QuantumCommon.PhaseRateOrder
import QuantumCommon.ArcPhase

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


set_option maxHeartbeats 900000 in
theorem arc_amplitude {n h w D U C L d e : ℝ}
    (hn : 0 < n) (hh : 0 < h) (hhn : h ≤ n)
    (hw : 0 < w) (hD : 0 < D) (hU : 0 < U) (hC : 0 < C) (hL : 0 < L)
    (hd : 0 < d) (hb : w*√d ≤ D) (he : e ≤ U*(√d)^3)
    (hw' : 32*(1+U*D^3) ≤ w) (hn' : 4*C*√D/L ≤ n/w^3) :
    (√(n/w^3))⁻¹ * exp (-n*((w/32)/w^3)) ≤
      w*(L*(exp (-h*e) / √(h*√d))) / (4*C) := by
  have hz : 0 < √(n/w^3) := by positivity
  have hv : 0 < √(h*√d) := by positivity
  have hm : √(h*√d) ≤ w*√(n/w^3)*√D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hD.le]
    rw [show w^2*(n/w^3)=n/w by field_simp]
    calc
      _ ≤ n*√d := mul_le_mul_of_nonneg_right hhn (by positivity)
      _ = n/w*(w*√d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have ht : h*e + n/w^3 ≤ n*((w/32)/w^3) := by
    have ha := pow_le_pow_left₀ (by positivity) hb 3
    rw [mul_pow] at ha
    have hg : h*e*w^3 ≤ n*(U*D^3) := by
      calc
        _ ≤ n*(U*(√d)^3)*w^3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he hh.le |>.trans
            (mul_le_mul_of_nonneg_right hhn (by positivity))) (by positivity)
        _ = n*(U*(w^3*(√d)^3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hU.le) hn.le
    rw [← mul_div_assoc,← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
    linarith only [hg,mul_le_mul_of_nonneg_left hw' hn.le]
  have hx : exp (-n*((w/32)/w^3))*exp (n/w^3) ≤ exp (-h*e) := by
    rw [← exp_add,exp_le_exp];linarith only [ht]
  have hc : 4*C*√D ≤ exp (n/w^3)*L :=
    (div_le_iff₀ hL).mp (hn'.trans (by linarith [add_one_le_exp (n/w^3)]))
  rw [le_div_iff₀ (by positivity),← mul_div_assoc L,← mul_div_assoc w,← mul_assoc w,le_div_iff₀ hv]
  calc
    _ ≤ ((√(n/w^3))⁻¹ * exp (-n*((w/32)/w^3)) * (4*C)) * (w*√(n/w^3)*√D) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = w*(exp (-n*((w/32)/w^3)) * (4*C*√D)) := by field_simp
    _ ≤ w*(exp (-n*((w/32)/w^3)) * (exp (n/w^3)*L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) hw.le
    _ ≤ w*L*exp (-h*e) := by
      linarith only [mul_le_mul_of_nonneg_left hx (mul_pos hw hL).le]

end QuantumCommon
