import QuantumCommon.StripSignedRate
import QuantumCommon.StripSourceLog
import QuantumCommon.StripSignedFactor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


theorem strip_log_scale {a t : ℝ} (ht : 0 ≤ t) (ha : t < a) :
    (a^2-t^2)*stripSignedLog (t/a) = a*t-t^3*stripKernel (t^2/a^2)/a := by
  have ha' := ht.trans_lt ha
  have hv : |t/a| < 1 := by
    rw [abs_of_nonneg (by positivity),div_lt_iff₀ ha',one_mul]; exact ha
  have he := strip_kernel_log hv
  rw [div_pow] at he
  unfold stripSignedLog
  calc
    _ = a^2*((1-t^2/a^2)*(log (1+t/a)-log (1-t/a))/2) := by field_simp
    _ = _ := by rw [he]; field_simp

set_option maxHeartbeats 2000000 in
theorem strip_log_sum {A B C c s x y t D : ℝ}
    (hc : 0 < c) (hs : 0 < s) (ht : 0 ≤ t)
    (ha : t < A) (hb : s*t < B) (hd : c*t < C)
    (hx : x = (A^2-t^2)/D) (hf : 1-y = (B^2-(s*t)^2)/D)
    (hy : y = (C^2-(c*t)^2)/D) (hl : -A+s*B-c*C=0) :
    -x*stripSignedLog (t/A)+(1-y)*stripSignedLog (s*t/B)-y*stripSignedLog (c*t/C) =
      t^2*t*((stripKernel (t^2/A^2)/A - s^3*stripKernel (s^2*t^2/B^2)/B +
        c^3*stripKernel (c^2*t^2/C^2)/C)/D) := by
  rw [hf,hx,hy,neg_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    strip_log_scale ht ha,strip_log_scale (mul_nonneg hs.le ht) hb,
    strip_log_scale (mul_nonneg hc.le ht) hd,mul_pow s t 2,mul_pow c t 2]
  rw [div_eq_mul_inv _ D,div_eq_mul_inv _ D,div_eq_mul_inv _ D,div_eq_mul_inv _ D]
  linear_combination t*D⁻¹*hl

theorem strip_square_nonneg {c s x y η : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η) :
    0 ≤ stripSignedSquare c s x y :=
  mul_nonneg hp.2 (phase_region_root hc hs hη hp).1.le

theorem strip_identity {c s x y η : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hu : c^2+s^2=1) (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η) :
    phaseRate c s x y =
      stripSignedSquare c s x y*√(stripSignedSquare c s x y)*stripSignedFactor c s x y := by
  obtain ⟨_,ht,ha,hb,hd,hx,hf,hy,hl⟩ := strip_signed_laws hc hs hu hη hp
  have he := strip_log_sum hc hs ht ha hb hd hx hf hy hl
  have ht' : stripSignedT c s x y ^ 2 = stripSignedSquare c s x y :=
    sq_sqrt (strip_square_nonneg hc hs hη hp)
  rw [ht'] at he
  exact (strip_signed_rate hc hs hu hη hp).trans he

end QuantumCommon
