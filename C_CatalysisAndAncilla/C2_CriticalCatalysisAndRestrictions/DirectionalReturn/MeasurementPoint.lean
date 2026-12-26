import MeasurementScore

noncomputable section
namespace MeasuredRadius
open Real
set_option maxHeartbeats 1000000

variable {l t p q x y r s a : ℝ}

theorem point_scale (l t : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    point l t (p*r) (q*s) = sqrt (p*q) * point l (t-log (p/q)) r s := by
  rcases hr.eq_or_lt with e|hr
  · simp [← e,point_zero_left]
  rcases hs.eq_or_lt with e|hs
  · simp [← e,point_zero_right]
  rw [point,point,mul_mul_mul_comm p r q s,sqrt_mul (mul_pos hp hq).le,mul_div_mul_comm,
    log_mul (div_pos hp hq).ne' (div_pos hr hs).ne',sub_add_eq_sub_sub,mul_assoc]

theorem point_pos (l t : ℝ) (hp : 0 < p) (hq : 0 < q) : 0 < point l t p q := by
  unfold point
  positivity

theorem point_log (l t : ℝ) (hp : 0 < p) (hq : 0 < q) :
    log (point l t p q) = (log p + log q)/2 - l * |t-log (p/q)| := by
  rw [point,log_mul (sqrt_pos.mpr (mul_pos hp hq)).ne' (exp_pos _).ne',
    log_sqrt (mul_pos hp hq).le,log_mul hp.ne' hq.ne',log_exp]
  ring

theorem mix_log (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ 1-a) :
    0 < a*x+(1-a)*y ∧ a*log x+(1-a)*log y ≤ log (a*x+(1-a)*y) := by
  let z := a*x+(1-a)*y
  have hz : 0 < z := by
    unfold z
    rcases ha.eq_or_lt with h|h
    · simpa [← h] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  refine ⟨hz,?_⟩
  have u := log_le_sub_one_of_pos (div_pos hx hz)
  have v := log_le_sub_one_of_pos (div_pos hy hz)
  rw [log_div hx.ne' hz.ne'] at u
  rw [log_div hy.ne' hz.ne'] at v
  have e : a*(x/z)+(1-a)*(y/z) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_self hz.ne'
  change a*log x+(1-a)*log y ≤ log z
  linarith only [e,mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left v hb]

def blend (l t x y : ℝ) := if log (x/y) ≤ t then 1/2+l else 1/2-l

theorem blend_range (hl : 0 ≤ l) (hl' : l ≤ 1/2) (t x y : ℝ) :
    0 ≤ blend l t x y ∧ 0 ≤ 1-blend l t x y := by
  unfold blend
  split <;> constructor <;> linarith

theorem point_tangent (hl : 0 ≤ l) (hl' : l ≤ 1/2) (t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    point l t p q ≤ point l t x y *
      (blend l t x y*(p/x)+(1-blend l t x y)*(q/y)) := by
  obtain ⟨ha,hb⟩ := blend_range hl hl' t x y
  have wp := point_pos l t hx hy
  rcases hp.eq_or_lt with e|hp
  · rw [← e,point_zero_left]; positivity
  rcases hq.eq_or_lt with e|hq
  · rw [← e,point_zero_right]; positivity
  obtain ⟨hz,hz'⟩ := mix_log (div_pos hp hx) (div_pos hq hy) ha hb
  rw [mul_comm,← div_le_iff₀ wp,← log_le_log_iff (div_pos (point_pos l t hp hq) wp) hz]
  refine le_trans ?_ hz'
  rw [log_div (point_pos l t hp hq).ne' wp.ne',point_log l t hp hq,point_log l t hx hy,
    log_div hp.ne' hx.ne',log_div hq.ne' hy.ne']
  unfold blend
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have e := mul_le_mul_of_nonneg_left (le_abs_self (t-log (p/q))) hl
    rw [log_div hx.ne' hy.ne',log_div hp.ne' hq.ne']
    rw [log_div hp.ne' hq.ne'] at e
    linarith only [e]
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    have e := mul_le_mul_of_nonneg_left (neg_le_abs (t-log (p/q))) hl
    rw [log_div hx.ne' hy.ne',log_div hp.ne' hq.ne']
    rw [log_div hp.ne' hq.ne'] at e
    linarith only [e]

theorem point_sum {I : Type} [Fintype I] {p q : I → ℝ} (hl : 0 ≤ l)
    (hl' : l ≤ 1/2) (t : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∑ i, point l t (p i) (q i) ≤ point l t (∑ i, p i) (∑ i, q i) := by
  have zero (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (e : 0 = ∑ i, w i) (i : I) : w i = 0 := by
    exact le_antisymm ((Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans e.ge)
      (hw i)
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)).eq_or_lt with e|hx
  · simp [zero p hp e,point_zero_left]
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hq i)).eq_or_lt with e|hy
  · simp [zero q hq e,point_zero_right]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    point_tangent hl hl' t hx hy (hp i) (hq i)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_div,← Finset.sum_div,div_self hx.ne',div_self hy.ne']
  ring

end MeasuredRadius

#print axioms MeasuredRadius.point_scale
#print axioms MeasuredRadius.point_pos
#print axioms MeasuredRadius.point_log
#print axioms MeasuredRadius.mix_log
#print axioms MeasuredRadius.blend
#print axioms MeasuredRadius.blend_range
#print axioms MeasuredRadius.point_tangent
#print axioms MeasuredRadius.point_sum
