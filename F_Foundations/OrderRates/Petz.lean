import Joint

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped ComplexOrder
namespace QCert

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def petzMoment (A B : Sq I) (t : ℝ) : ℝ := (mpow A t * mpow B (1-t)).trace.re

/-- Petz divergence, applied below to strictly positive normalized inputs at 0 < t < 1. -/
def petz (A B : Sq I) (t : ℝ) : ℝ := Real.log (petzMoment A B t) / (t-1)

theorem petz_blk {A B : Sq I} {U V : Sq J} (ha : A.PosDef) (hb : B.PosDef)
    (hu : U.PosDef) (hv : V.PosDef) (t : ℝ) :
    petzMoment (blk A U) (blk B V) t = petzMoment A B t + petzMoment U V t := by
  rw [petzMoment,mpow_blk ha hu,mpow_blk hb hv,blk_mul,blk_trace,Complex.add_re]
  rfl

theorem petz_scale {A B : Sq I} {w : ℝ} (ha : A.PosDef) (hb : B.PosDef)
    (hw : 0 < w) (t : ℝ) :
    petzMoment ((w:ℂ) • A) ((w:ℂ) • B) t = w * petzMoment A B t := by
  rw [petzMoment,mpow_scale ha hw,mpow_scale hb hw,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Complex.ofReal_mul,← Real.rpow_add hw,show t+(1-t) = 1 by ring,Real.rpow_one,
    trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rfl

def petzSum (x y t : ℝ) : ℝ := x^t*y^(1-t) + y^t*x^(1-t)

theorem petz_self {x : ℝ} (hx : 0 < x) (t : ℝ) : x^t*x^(1-t) = x := by
  rw [← Real.rpow_add hx, show t+(1-t) = 1 by ring, Real.rpow_one]

theorem petz_mix {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : x+y=1)
    (hh : 0 ≤ h) (hu : h ≤ 1) (t : ℝ) :
    petzMoment (tilt x y h) (two x y) t = (1-h) + h*petzSum x y t := by
  have he : mpow (tilt x y h) t = tilt (x^t) (y^t) h := by
    change mpow (rot h (two x y)) t = rot h (two (x^t) (y^t))
    rw [rot_mpow hh hu (two_pos hx hy),two_mpow hx hy]
  rw [petzMoment,he,two_mpow hx hy,two,realDiag,trace_fin_two,
    mul_diagonal,mul_diagonal,tilt00 hh hu,tilt11 hh hu]
  simp [Complex.mul_re,Complex.mul_im,petzSum]
  linear_combination (1-h)*(petz_self hx t) + (1-h)*(petz_self hy t) + (1-h)*hs

theorem petz_right_eq (t : ℝ) :
    petzMoment rightR rightS t = 1-noise + noise * petzSum freq rare t :=
  petz_mix (by norm_num [freq,rare,noise]) (by norm_num [rare,noise])
    (by unfold freq; ring) (by norm_num [noise]) (by norm_num [noise]) t

theorem petz_left_eq (t : ℝ) :
    petzMoment leftR leftS t =
      (1-noise) * (1/2 + 1/2 * petzSum large small t) + noise * petzSum freq rare t := by
  have hp : 0 < noise := by norm_num [noise]
  have hq : 0 < 1-noise := by norm_num [noise]
  have hr : 0 < rare := by norm_num [rare,noise]
  have hf : 0 < freq := by norm_num [freq,rare,noise]
  have h₁ := two_pos hr hf
  have h₂ := two_pos hf hr
  have h₃ : (tilt large small (1/2)).PosDef :=
    rot_pos (h := 1/2) (by norm_num) (by norm_num) target_pos
  rw [leftR,leftS,petz_blk (scale_posDef h₃ hq) (scale_posDef target_pos hq)
    (scale_posDef h₁ hp) (scale_posDef h₂ hp), petz_scale h₃ target_pos hq,
    petz_scale h₁ h₂ hp,← tilt_one freq rare]
  rw [petz_mix (x:=large) (y:=small) (by norm_num [large,noise]) (by norm_num [small,noise])
    (by unfold large small; ring) (by norm_num) (by norm_num),
    petz_mix hf hr (by unfold freq; ring) (by norm_num) (by norm_num)]
  ring

theorem petz_sum_lt {x y t : ℝ} (hy : 0 < y) (hxy : y < x) (hs : x+y=1)
    (ht : 0 < t) (hu : t < 1) : petzSum x y t < 1 := by
  have h := mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hy.le hxy ht))
    (sub_pos.mpr (Real.rpow_lt_rpow hy.le hxy (sub_pos.mpr hu)))
  rw [sub_mul,mul_sub,mul_sub,petz_self (hy.trans hxy),petz_self hy] at h
  unfold petzSum
  linarith

theorem petz_sum_lb {x y t : ℝ} (hy : rare ≤ y) (hxy : y ≤ x) (hs : x+y=1)
    (hu : t < 1) : rare^(1-t) ≤ petzSum x y t := by
  have hr : 0 < rare := by norm_num [rare,noise]
  have hpy := hr.trans_le hy
  have hpx := hpy.trans_le hxy
  have hx : x ≤ x^t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpx
      (show x ≤ 1 by linarith) hu.le
  have hy' : y ≤ y^t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpy
      (show y ≤ 1 by linarith) hu.le
  have hs' := sub_nonneg.mpr hu.le
  have hn := (Real.rpow_pos_of_pos hr (1-t)).le
  have h₁ := mul_le_mul hx (Real.rpow_le_rpow hr.le hy hs') hn (hpx.le.trans hx)
  have h₂ := mul_le_mul hy' (Real.rpow_le_rpow hr.le (hy.trans hxy) hs') hn (hpy.le.trans hy')
  unfold petzSum
  calc
    _ = x * rare^(1-t) + y * rare^(1-t) := by rw [← add_mul,hs,one_mul]
    _ ≤ _ := add_le_add h₁ h₂

theorem petz_lb {t : ℝ} (hu : t < 1) :
    rare^(1-t) ≤ petzMoment leftR leftS t := by
  have h := petz_sum_lb (x:=large) (y:=small) (by norm_num [small,rare,noise])
    (by norm_num [large,small,noise]) (by unfold large small; ring) hu
  have g := petz_sum_lb (x:=freq) (y:=rare) le_rfl
    (by norm_num [freq,rare,noise]) (by unfold freq; ring) hu
  have a : rare^(1-t) ≤ 1 :=
    Real.rpow_le_one (by norm_num [rare,noise]) (by norm_num [rare,noise]) (sub_nonneg.mpr hu.le)
  have b : rare^(1-t) ≤ 1/2 + 1/2 * petzSum large small t := by linarith only [h,a]
  rw [petz_left_eq]
  linarith only [mul_le_mul_of_nonneg_left b (by norm_num [noise] : 0 ≤ 1-noise),
    mul_le_mul_of_nonneg_left g (by norm_num [noise] : 0 ≤ noise)]

theorem petz_chain {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    0 < petzMoment leftR leftS t ∧
    petzMoment leftR leftS t < petzMoment rightR rightS t ∧
    petzMoment rightR rightS t < 1 := by
  refine ⟨(Real.rpow_pos_of_pos (by norm_num [rare,noise] : 0 < rare) _).trans_le
    (petz_lb hu), ?_⟩
  rw [petz_left_eq,petz_right_eq]
  have h := petz_sum_lt (x:=large) (y:=small) (by norm_num [small,noise])
    (by norm_num [large,small,noise]) (by unfold large small; ring) ht hu
  have g := petz_sum_lt (x:=freq) (y:=rare) (by norm_num [rare,noise])
    (by norm_num [freq,rare,noise]) (by unfold freq; ring) ht hu
  constructor
  · linarith only [mul_lt_mul_of_pos_left h (by norm_num [noise] : 0 < 1-noise)]
  · linarith only [mul_lt_mul_of_pos_left g (by norm_num [noise] : 0 < noise)]

theorem petz_right_pos {t : ℝ} (ht : 0 < t) (hu : t < 1) : 0 < petz rightR rightS t := by
  obtain ⟨h,g,a⟩ := petz_chain ht hu
  exact div_pos_of_neg_of_neg (Real.log_neg (h.trans g) a) (sub_neg.mpr hu)

theorem petz_strict {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    petz rightR rightS t < petz leftR leftS t := by
  obtain ⟨h,g,_⟩ := petz_chain ht hu
  rw [petz,petz,div_eq_mul_inv,div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (Real.log_lt_log h g)
    (by simpa only [one_div] using div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hu))

theorem petz_compare {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    petz rightR rightS t ≤ petz leftR leftS t := (petz_strict ht hu).le

theorem petz_upper {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    petz leftR leftS t ≤ -Real.log rare := by
  have hr : 0 < rare := by norm_num [rare,noise]
  have h := (Real.log_le_log_iff (Real.rpow_pos_of_pos hr _) (petz_chain ht hu).1).mpr (petz_lb hu)
  rw [Real.log_rpow hr] at h
  rw [petz,div_le_iff_of_neg (sub_neg.mpr hu)]
  linarith

theorem petz_flip {A B : Sq I} (t : ℝ) :
    petzMoment B A t = petzMoment A B (1-t) := by
  rw [petzMoment,petzMoment,sub_sub_cancel,Matrix.trace_mul_comm]

theorem petz_sum_flip (x y t : ℝ) : petzSum x y (1-t) = petzSum x y t := by
  rw [petzSum,petzSum,sub_sub_cancel]
  ring

theorem petz_reverse_left (t : ℝ) : petz leftS leftR t = petz leftR leftS t := by
  rw [petz,petz,petz_flip,petz_left_eq,petz_left_eq,petz_sum_flip,petz_sum_flip]

theorem petz_reverse_right (t : ℝ) : petz rightS rightR t = petz rightR rightS t := by
  rw [petz,petz,petz_flip,petz_right_eq,petz_right_eq,petz_sum_flip]

end QCert
#print axioms QCert.petzMoment
#print axioms QCert.petz
#print axioms QCert.petz_blk
#print axioms QCert.petz_scale
#print axioms QCert.petzSum
#print axioms QCert.petz_self
#print axioms QCert.petz_mix
#print axioms QCert.petz_right_eq
#print axioms QCert.petz_left_eq
#print axioms QCert.petz_sum_lt
#print axioms QCert.petz_sum_lb
#print axioms QCert.petz_lb
#print axioms QCert.petz_chain
#print axioms QCert.petz_right_pos
#print axioms QCert.petz_strict
#print axioms QCert.petz_compare
#print axioms QCert.petz_upper
#print axioms QCert.petz_flip
#print axioms QCert.petz_sum_flip
#print axioms QCert.petz_reverse_left
#print axioms QCert.petz_reverse_right
