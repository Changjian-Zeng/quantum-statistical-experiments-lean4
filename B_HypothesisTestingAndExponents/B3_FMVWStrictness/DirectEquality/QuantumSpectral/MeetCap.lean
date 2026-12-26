import QuantumSpectral.MeetEndpoints
import QuantumSpectral.MeetScaled
import QuantumSpectral.MeetScalar

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


variable {x y h r : ℝ}

def shortCap (r h : ℝ) := Real.exp (h*(r-shortR)) * Real.sqrt (shortX h * (1/2))

theorem short_cap_pos (r h : ℝ) : 0 < shortCap r h := by
  have u := shortU_pos h
  have v := shortV_pos h
  unfold shortCap shortX
  positivity

theorem short_cap_zero (r : ℝ) : shortCap r 0 = 1/2 := by
  unfold shortCap
  rw [zero_mul,Real.exp_zero,one_mul,Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num [shortX,shortU,shortV]

theorem short_cap_one (r : ℝ) : shortCap r 1 = Real.exp r * (8/33) := by
  have t : Real.sqrt (shortX 1 * (1/2)) = 1/2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num [shortX,shortU,shortV,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 20/33),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5/33),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8/33)]
  rw [shortCap,t,one_mul,Real.exp_sub,shortR,Real.exp_log (by norm_num)]
  ring

theorem short_cap_eq (r : ℝ) (ha : 0 < h) (hb : h < 1) :
    Real.exp ((1/(1-h)) * -(h*r)) *
      ((Real.exp (h*(r-shortR))*(1/2*shortV h))^(1/(1-h):ℝ) +
      (Real.exp (h*(r-shortR))*(1/2*shortV h))^(1/(1-h):ℝ)) = 1 := by
  have p := shortV_pos h
  have t := shortX_eq ha hb
  rw [shortX_prod] at t
  rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← mul_add,← mul_assoc,
    ← Real.exp_add,show 1/(1-h) * -(h*r) + h*(r-shortR)*(1/(1-h)) =
      1/(1-h) * -(h*shortR) by ring]
  exact t

theorem short_cap_amgm (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < h) (hb : h < 1)
    (H : Real.exp ((1/(1-h)) * -(h*r)) *
      ((x*shortU h)^(1/(1-h):ℝ) + (y*shortV h)^(1/(1-h):ℝ)) ≤ 1) :
    x*y ≤ (shortCap r h)^2 := by
  have px : 0 < shortX h := by linarith [shortX_gt ha hb]
  have pu := shortU_pos h
  have pv := shortV_pos h
  let p := 1/(1-h)
  have pp : 0 < p := one_div_pos.mpr (by linarith)
  let a := (x*shortU h)^p
  let b := (y*shortV h)^p
  let c := (Real.exp (h*(r-shortR))*(1/2*shortV h))^p
  have le : a + b ≤ c + c := le_of_mul_le_mul_left (H.trans_eq (short_cap_eq r ha hb).symm)
    (Real.exp_pos _)
  have ap : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have bp : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have prod : a * b ≤ c * c := by
    nlinarith [sq_nonneg (a-b),sq_le_sq' (show -(c+c) ≤ a+b by linarith) le]
  unfold a b c at prod
  rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)] at prod
  have l : (x*shortU h) * (y*shortV h) ≤
      (Real.exp (h*(r-shortR))*(1/2*shortV h)) *
        (Real.exp (h*(r-shortR))*(1/2*shortV h)) := by
    by_contra! gt
    exact prod.not_gt (Real.rpow_lt_rpow (by positivity) gt pp)
  rw [shortCap,mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < shortU h*shortV h by positivity)
  calc
    _ = (x * shortU h) * (y * shortV h) := by ring
    _ ≤ _ := l
    _ = _ := by linear_combination -(Real.exp (h*(r-shortR)))^2*(1/2 * shortV h) * shortX_prod h


theorem short_cap_order {P : Space 4} (hp : P.PosSemidef) (k : shortA*P=shortCommon)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : shortDiag x y ≤ Real.exp r • P) :
    x*y ≤ (shortCap r 1)^2 := by
  have tr := trace_mono PosSemidef.one (short_conjugate (A:=shortA) h)
  have f : shortJ * shortDiag x y = shortDiag x y := by rw [shortJ_diag,shortDiag_mul,one_mul,one_mul]
  rw [Matrix.one_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    shortA_fixed (shortDiag_psd hx hy) f,(shortA_compress hp k).1,
    shortDiag_trace,shortCommon,shortJ_diag,shortDiag_smul,shortDiag_smul,shortDiag_trace] at tr
  rw [short_cap_one]
  nlinarith [sq_nonneg (x-y),sq_le_sq' (show
    -(Real.exp r*(8/33*1) + Real.exp r*(8/33*1)) ≤ x+y by linarith) tr]

theorem short_cap_left (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ)
    (dom : shortDiag x y ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortP})) :
    ∃ h ∈ Icc (0:ℝ) 1, x*y ≤ (shortCap r h)^2 := by
  have z : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  rcases hx.eq_or_lt with a|a
  · exact ⟨0,z,by rw [← a,zero_mul]; exact sq_nonneg _⟩
  rcases hy.eq_or_lt with b|b
  · exact ⟨0,z,by rw [← b,mul_zero]; exact sq_nonneg _⟩
  rcases (single_dom_iff (shortP_flat.1.smul (Real.exp_pos _).le)
    (shortDiag_psd hx hy)).mp dom with t|l|⟨h,hi,_,e⟩
  · rw [shortDiag_trace] at t
    refine ⟨0,z,?_⟩
    rw [short_cap_zero]
    nlinarith [sq_nonneg (x-y),sq_le_sq' (show -1 ≤ x+y by linarith) t]
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,short_cap_order shortP_flat.1 shortA_P hx hy l⟩
  · rw [meet_scaled_left a b] at e
    exact ⟨h,⟨hi.1.le,hi.2.le⟩,short_cap_amgm hx hy hi.1 hi.2 e⟩

theorem short_cap_right (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ)
    (dom : shortDiag y x ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortQ})) :
    ∃ h ∈ Icc (0:ℝ) 1, x*y ≤ (shortCap r h)^2 := by
  have z : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  rcases hx.eq_or_lt with a|a
  · exact ⟨0,z,by rw [← a,zero_mul]; exact sq_nonneg _⟩
  rcases hy.eq_or_lt with b|b
  · exact ⟨0,z,by rw [← b,mul_zero]; exact sq_nonneg _⟩
  rcases (single_dom_iff (shortQ_flat.1.smul (Real.exp_pos _).le)
    (shortDiag_psd hy hx)).mp dom with t|l|⟨h,hi,_,e⟩
  · rw [shortDiag_trace] at t
    refine ⟨0,z,?_⟩
    rw [short_cap_zero]
    nlinarith [sq_nonneg (x-y),sq_le_sq' (show -1 ≤ y+x by linarith) t]
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,by
      rw [mul_comm]; exact short_cap_order shortQ_flat.1 shortA_Q hy hx l⟩
  · rw [meet_scaled_right a b] at e
    exact ⟨h,⟨hi.1.le,hi.2.le⟩,short_cap_amgm hx hy hi.1 hi.2 e⟩

end QuantumSpectral

#print axioms QuantumSpectral.shortCap
#print axioms QuantumSpectral.short_cap_pos
#print axioms QuantumSpectral.short_cap_zero
#print axioms QuantumSpectral.short_cap_one
#print axioms QuantumSpectral.short_cap_eq
#print axioms QuantumSpectral.short_cap_amgm
#print axioms QuantumSpectral.short_cap_order
#print axioms QuantumSpectral.short_cap_left
#print axioms QuantumSpectral.short_cap_right
