import QuantumSpectral.MeetMid

noncomputable section
namespace QuantumSpectral

def shortR : ℝ := Real.log (33/16)

def shortX (h : ℝ) : ℝ := shortV h / (2 * shortU h)

theorem shortX_gt {h : ℝ} (ha : 0 < h) (hb : h < 1) : 1/2 < shortX h := by
  have p := shortU_pos h
  rw [shortX,lt_div_iff₀ (by positivity)]
  linarith [shortU_lt_shortV ha hb]

theorem shortX_prod (h : ℝ) : shortX h * shortU h = 1/2 * shortV h := by
  have p := shortU_pos h
  unfold shortX
  field_simp

theorem shortX_eq {h : ℝ} (_ha : 0 < h) (hb : h < 1) :
    Real.exp ((1/(1-h)) * -(h*shortR)) *
    ((shortX h*shortU h)^(1/(1-h):ℝ) + (1/2*shortV h)^(1/(1-h):ℝ)) = 1 := by
  have p := shortV_pos h
  have logV : Real.log (shortV h) = h * Real.log (33/8) := by
    unfold shortV
    rw [Real.log_rpow (by norm_num), neg_mul, ← mul_neg, ← Real.log_inv,inv_div]
  have logq : Real.log (33/8) = shortR + Real.log 2 := by
    rw [shortR, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have lx : Real.log (1/2 * shortV h) = -(Real.log 2) + h * (shortR + Real.log 2) := by
    rw [Real.log_mul (by norm_num) (by positivity),logV,logq,one_div,Real.log_inv]
  rw [shortX_prod,Real.rpow_def_of_pos (by positivity),lx,mul_add,← Real.exp_add]
  have w : 1/(1-h) * -(h*shortR) +
      (-Real.log 2 + h * (shortR + Real.log 2)) * (1/(1-h)) = -Real.log 2 := by
    have ne : 1-h ≠ 0 := by linarith
    field_simp
    ring
  rw [w,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem shortX_lt {h t : ℝ} (ha : 0 < h) (hb : h < 1) (ht : 0 < t)
    (H : Real.exp ((1/(1-h)) * -(h*shortR)) *
      ((t*shortU h)^(1/(1-h):ℝ) + (t*shortV h)^(1/(1-h):ℝ)) ≤ 1) :
    t < Real.sqrt (shortX h * (1/2)) := by
  have px : 0 < shortX h := by linarith [shortX_gt ha hb]
  have pu := shortU_pos h
  have pv := shortV_pos h
  let p := 1/(1-h)
  have pp : 0 < p := one_div_pos.mpr (by linarith)
  let a := (t*shortU h)^p
  let b := (t*shortV h)^p
  let c := (1/2*shortV h)^p
  have lt : a < b := Real.rpow_lt_rpow (by positivity)
    (mul_lt_mul_of_pos_left (shortU_lt_shortV ha hb) ht) pp
  have z := shortX_eq ha hb
  rw [shortX_prod] at z
  have le : a + b ≤ c + c := le_of_mul_le_mul_left (H.trans_eq z.symm) (Real.exp_pos _)
  have ap : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have prod : a * b < c * c := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr lt),sq_le_sq' (show -(c+c) ≤ a+b by linarith) le]
  unfold a b c at prod
  rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)] at prod
  have l : (t*shortU h) * (t*shortV h) < (1/2*shortV h) * (1/2*shortV h) := by
    by_contra! hge
    exact prod.not_ge (Real.rpow_le_rpow (by positivity) hge pp.le)
  apply (Real.lt_sqrt ht.le).mpr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ shortU h*shortV h by positivity)
  calc
    _ = (t * shortU h) * (t * shortV h) := by ring
    _ < _ := l
    _ = (shortX h * (1/2)) * (shortU h * shortV h) := by
      linear_combination -(1/2 * shortV h) * shortX_prod h

end QuantumSpectral

#print axioms QuantumSpectral.shortR
#print axioms QuantumSpectral.shortX
#print axioms QuantumSpectral.shortX_gt
#print axioms QuantumSpectral.shortX_prod
#print axioms QuantumSpectral.shortX_eq
#print axioms QuantumSpectral.shortX_lt
