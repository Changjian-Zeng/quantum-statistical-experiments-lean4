import QuantumCommon.SourceSize

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

variable {a b L t v w P T : ℝ} {m n : ℕ}

def bandWidth (a b L w : ℝ) := √((a+b)/(4*max L 1))/w

theorem band_width (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hw : 1 ≤ w) :
    0 < bandWidth a b L w ∧ max L 1 * bandWidth a b L w ^ 2 = (a+b)/4/w^2 := by
  have h : 0 < max L 1 := by positivity
  unfold bandWidth
  refine ⟨by positivity,?_⟩
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

theorem band_slack (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hm : 0 < m) (hmn : m ≤ n) (hd : (n:ℝ)-m ≤ w) (hw : 1 ≤ w)
    (hP : 16384 ≤ P) (hT : 8*T ≤ P) (hn : P*w^3 ≤ n)
    (ht : t ≤ n*T-(n:ℝ)/w^2/2) (hv : v ≤ n*T-(n:ℝ)/w^2/2) :
    a*t+b*v+max L 1*bandWidth a b L w^2*m ≤ m*((a+b)*T) - (a+b)*log (√m) := by
  have hw' := zero_lt_one.trans_le hw
  obtain ⟨_,hS,hs⟩ := source_window_size hw hP hn
  have hlog := source_window_log hm (hP.trans hS) ((Nat.cast_le.mpr hmn).trans hs)
  rw [Real.log_sqrt (Nat.cast_nonneg _)]
  have hg : P*w ≤ (n:ℝ)/w^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hn
  have hmn' : (m:ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hT' : ((n:ℝ)-m)*T ≤ (n:ℝ)/w^2/8 := by
    linarith only [mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hmn'),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ P by linarith),hg]
  have hT'' : a*t+b*v ≤ (a+b)*(n*T-(n:ℝ)/w^2/2) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ht ha.le) (mul_le_mul_of_nonneg_left hv hb.le)
  have hcost : max L 1 * bandWidth a b L w ^ 2*m ≤ (a+b)*((n:ℝ)/w^2)/4 := by
    rw [(band_width ha hb hL hw).2]
    exact (mul_le_mul_of_nonneg_left hmn' (by positivity)).trans_eq (by ring)
  linarith only [hT'',hcost,mul_le_mul_of_nonneg_left hT' (add_pos ha hb).le,
    mul_le_mul_of_nonneg_left hlog (add_pos ha hb).le,
    show 0 ≤ (a+b)*((n:ℝ)/w^2) by positivity]

end QuantumCommon
