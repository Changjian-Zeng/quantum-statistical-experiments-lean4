import LineFamilies
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace LieMemory
open Complex
variable {w z : ℂ}

def halfChart (w : ℂ) : ℂ := 1/2 + 2 * arctan w / Real.pi

theorem halfChart_strip (hz : |z.re| ≤ 1) :
    halfChart (stripCoordinate z) = (z + 1)/2 := by
  have hp := Real.pi_pos
  have hm : -(Real.pi/2) < ((Real.pi : ℂ) * z / 4).re ∧
      ((Real.pi : ℂ) * z / 4).re < Real.pi/2 := by
    rw [div_ofNat_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    constructor <;> nlinarith
  have ne : (Real.pi : ℂ) * z / 4 ≠ (Real.pi : ℂ) / 2 := by
    intro h
    have q := hm.2
    rw [h,div_ofNat_re,ofReal_re] at q
    exact lt_irrefl _ q
  rw [halfChart,stripCoordinate,arctan_tan ne hm.1 hm.2.le]
  have hn := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem halfChart_inverse (hz : |(2*z-1).re| ≤ 1) :
    halfChart (stripCoordinate (2*z-1)) = z := by
  rw [halfChart_strip hz]
  ring

theorem strip_halfChart (hw : ‖w‖ < 1) :
    stripCoordinate (2*halfChart w-1) = w := by
  have h₁ : w ≠ I := by intro e; simp [e] at hw
  have h₂ : w ≠ -I := by intro e; simp [e] at hw
  have eq : (Real.pi : ℂ) * (2*halfChart w-1) / 4 = arctan w := by
    have hn := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold halfChart
    field_simp
    ring
  rw [stripCoordinate,eq,tan_arctan h₁ h₂]

theorem chart_fraction (hw : ‖w‖ < 1) :
    0 < ((1 + w*I) / (1 - w*I)).re := by
  have hn : 1 - w*I ≠ 0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    simp only [norm_one,norm_mul,norm_I,mul_one] at e
    exact hw.ne e.symm
  have h : normSq w < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  rw [normSq_apply] at h
  rw [div_re,← add_div]
  refine div_pos ?_ (normSq_pos.mpr hn)
  rw [add_re,sub_re,add_im,sub_im,one_re,one_im,mul_I_re,mul_I_im]
  nlinarith

theorem halfChart_mem (hw : ‖w‖ < 1) :
    0 < (halfChart w).re ∧ (halfChart w).re < 1 := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (chart_fraction hw)))
  have re : (halfChart w).re = 1/2 + arg ((1+w*I)/(1-w*I)) / Real.pi := by
    rw [halfChart,arctan,add_re,div_ofNat_re,one_re,div_ofReal_re]
    congr 2
    rw [← mul_assoc,show 2 * (-I / 2) = -I by ring,neg_mul,neg_re,I_mul_re,log_im,neg_neg]
  rw [re]
  have t : -(1/2:ℝ) < arg ((1+w*I)/(1-w*I)) / Real.pi ∧
      arg ((1+w*I)/(1-w*I)) / Real.pi < 1/2 := by
    rw [lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
    constructor <;> linarith
  constructor <;> linarith

theorem halfChart_on_slit (h : (1+w*I)/(1-w*I) ∈ slitPlane) :
    AnalyticAt ℂ halfChart w := by
  have ne : 1 - w*I ≠ 0 := by
    intro e
    rw [e,div_zero] at h
    simp at h
  have n : AnalyticAt ℂ (fun v : ℂ => 1+v*I) w := by fun_prop
  have d : AnalyticAt ℂ (fun v : ℂ => 1-v*I) w := by fun_prop
  have a := (n.div d ne).clog h
  have m := (analyticAt_const (v := -I/2)).mul a
  have k := (analyticAt_const (v := (2:ℂ))).mul m
  have q := k.div (analyticAt_const (v := (Real.pi:ℂ))) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (analyticAt_const (v := (1/2:ℂ))).add q

theorem halfChart_analytic (hw : ‖w‖ < 1) : AnalyticAt ℂ halfChart w :=
  halfChart_on_slit (mem_slitPlane_iff.mpr (Or.inl (chart_fraction hw)))

theorem halfChart_off_axis (hw : w.re ≠ 0) : AnalyticAt ℂ halfChart w := by
  have ne : 1 - w*I ≠ 0 := by
    intro h
    have e := congrArg Complex.im (sub_eq_zero.mp h)
    rw [one_im,mul_I_im] at e
    exact hw e.symm
  apply halfChart_on_slit
  refine mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [div_im,← sub_div]
  refine div_ne_zero ?_ (normSq_pos.mpr ne).ne'
  rw [add_re,sub_re,add_im,sub_im,one_re,one_im,mul_I_re,mul_I_im]
  convert mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) hw using 1
  ring

theorem halfChart_edge_analytic (hz : |z.re| = 1) :
    AnalyticAt ℂ halfChart (stripCoordinate z) := by
  apply halfChart_off_axis
  rcases eq_or_eq_neg_of_abs_eq hz with h | h
  · have e : z = 1 + I*z.im := by apply Complex.ext <;> simp [h]
    rw [e]
    exact (strip_height z.im).1.ne'
  · have e : z = -1 + I*z.im := by apply Complex.ext <;> simp [h]
    rw [e]
    exact (strip_height_left z.im).1.ne

end LieMemory
