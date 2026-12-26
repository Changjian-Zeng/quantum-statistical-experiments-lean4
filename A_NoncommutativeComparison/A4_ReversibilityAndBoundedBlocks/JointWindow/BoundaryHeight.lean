import CompleteReturn
import StripCoordinate

noncomputable section
namespace LieMemory
open Complex
open scoped ComplexConjugate

def boundaryHeight (w : ℂ) : ℝ := Real.log ((1 + w.im)/(1 - w.im)) / Real.pi

theorem boundaryHeight_measurable : Measurable boundaryHeight := by
  unfold boundaryHeight
  fun_prop

theorem strip_edge_fraction (u : ℝ) :
    let y := Real.pi * u / 4
    stripCoordinate (1 + I * u) =
      ((Real.cosh y:ℂ) + (Real.sinh y:ℂ) * I) / ((Real.cosh y:ℂ) - (Real.sinh y:ℂ) * I) := by
  intro y
  have e : (Real.pi:ℂ) * (1 + I * u) / 4 =
      ((Real.pi/4:ℝ):ℂ) + (y:ℂ) * I := by
    unfold y
    push_cast
    ring
  rw [stripCoordinate,e,tan_eq_sin_div_cos,sin_add,cos_add,sin_mul_I,cos_mul_I,
    ← ofReal_sin,← ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,
    ← ofReal_cosh,← ofReal_sinh,← mul_add,← mul_sub]
  exact mul_div_mul_left _ _ (by exact_mod_cast (show Real.sqrt 2 / 2 ≠ 0 by positivity))

theorem strip_edge_parts (u : ℝ) :
    let y := Real.pi * u / 4
    let C := Real.cosh y
    let S := Real.sinh y
    let w := stripCoordinate (1 + I * u)
    w.re = 1 / (C^2 + S^2) ∧ w.im = 2*C*S / (C^2 + S^2) := by
  intro y C S w
  have h : C^2 - S^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hw : w = ((C:ℂ) + (S:ℂ) * I) / ((C:ℂ) - (S:ℂ) * I) := strip_edge_fraction u
  rw [hw,div_re,div_im,normSq_apply]
  simp only [add_re,sub_re,add_im,sub_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,
    neg_zero,add_zero,sub_zero,zero_add,zero_sub]
  constructor
  · rw [← add_div,← h]
    ring
  · ring

theorem strip_height_ratio (u : ℝ) :
    let w := stripCoordinate (1 + I * u)
    (1 + w.im)/(1 - w.im) = Real.exp (Real.pi * u) := by
  intro w
  let y := Real.pi * u / 4
  let C := Real.cosh y
  let S := Real.sinh y
  have e : w.im = 2*C*S / (C^2 + S^2) := (strip_edge_parts u).2
  have pos : 0 < C := Real.cosh_pos _
  have den : 0 < C^2 + S^2 := by positivity
  have add : 1 + w.im = (C+S)^2 / (C^2 + S^2) := by
    rw [e]
    field_simp
    ring
  have sub : 1 - w.im = (C-S)^2 / (C^2 + S^2) := by
    rw [e]
    field_simp
    ring
  rw [add,sub,div_div_div_cancel_right₀ den.ne',
    show C+S = Real.exp y from Real.cosh_add_sinh _,
    show C-S = Real.exp (-y) from Real.cosh_sub_sinh _,
    pow_two,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
  congr 1
  unfold y
  ring

theorem strip_height (u : ℝ) :
    0 < (stripCoordinate (1 + I * u)).re ∧ boundaryHeight (stripCoordinate (1 + I * u)) = u := by
  constructor
  · rw [(strip_edge_parts u).1]
    have h := Real.cosh_pos (Real.pi * u / 4)
    positivity
  · rw [boundaryHeight,strip_height_ratio,Real.log_exp,mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem strip_height_left (u : ℝ) :
    (stripCoordinate (-1 + I * u)).re < 0 ∧ boundaryHeight (stripCoordinate (-1 + I * u)) = u := by
  have e : stripCoordinate (-1 + I * u) = -conj (stripCoordinate (1 + I * u)) := by
    have q : conj (4:ℂ) = 4 := by exact_mod_cast Complex.conj_ofReal 4
    rw [stripCoordinate,stripCoordinate,← tan_conj,← tan_neg,map_div₀,map_mul,
      map_add,map_mul,conj_ofReal,map_one,conj_I,conj_ofReal,q]
    congr 1
    ring
  rw [e,neg_re,conj_re,neg_neg_iff_pos]
  refine ⟨(strip_height u).1,?_⟩
  unfold boundaryHeight
  rw [neg_im,conj_im,neg_neg]
  exact (strip_height u).2

end LieMemory
