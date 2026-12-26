import Mathlib.Analysis.Complex.Poisson
import ArcFold
import ArcIntegral
import KernelSize

noncomputable section
namespace LieMemory
open Real AddCircle MeasureTheory
open scoped Real ComplexConjugate
variable {x t : ℝ}

theorem jacCos_cosh (ht : t ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    jacCos t * cosh (π * (rightArc t / 2)) = 1 := by
  have hc := jacCos_pos t ht
  let y := π * (rightArc t / 2)
  have key : cosh (π * rightArc t) + 1 = 2 / jacCos t ^ 2 := by
    obtain ⟨a,b⟩ := rightArc_sine t ht
    unfold jacCos at hc
    rw [rightArc_formula,mul_div_cancel₀ _ pi_ne_zero,cosh_eq,exp_neg,
      exp_log (div_pos a b),inv_div,jacCos]
    field_simp
    nlinarith [sin_sq_add_cos_sq (2*π*t)]
  rw [show π * rightArc t = 2*y by unfold y; ring,cosh_two_mul] at key
  have hs : cosh y ^ 2 = 1 / jacCos t ^ 2 := by
    rw [show 2 / jacCos t ^ 2 = 2 * (1 / jacCos t ^ 2) by ring] at key
    linarith [cosh_sq_sub_sinh_sq y]
  apply (sq_eq_sq₀ (mul_pos hc (cosh_pos _)).le zero_le_one).mp
  rw [mul_pow,hs,mul_one_div,div_self (pow_ne_zero 2 hc.ne'),one_pow]

theorem half_kernel_real (w t : ℝ) :
    poissonKernel 0 (w:ℂ) (fourier 1 (mirrorPoint (t : BoundaryCircle))) =
      (1 - w^2) / (1 + w^2 + 2 * jacCos t * w) := by
  let z := fourier 1 (mirrorPoint (t : BoundaryCircle))
  have hz : ‖z‖ = 1 := by unfold z; rw [fourier_apply,Circle.norm_coe]
  have hr : z.re = -jacCos t := by
    unfold z
    rw [mirror_character,Complex.neg_re,Complex.conj_re,jacCos_re]
  have he : ‖z - (w:ℂ)‖ ^ 2 = 1 + w^2 + 2 * jacCos t * w := by
    have h : ‖z‖ ^ 2 = 1 := by rw [hz,one_pow]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr] at h
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,hr]
    nlinarith
  change poissonKernel 0 (w:ℂ) z = _
  rw [poissonKernel,sub_zero,sub_zero,hz,he,one_pow,Complex.norm_real,norm_eq_abs,sq_abs]

theorem half_kernel_trig {a : ℝ} (ha : cos a ≠ 0) (j : ℝ) :
    (1 - tan a ^ 2) / (1 + tan a ^ 2 + 2*j*tan a) =
      cos (2*a) / (1 + j*sin (2*a)) := by
  have h₁ : (1 - tan a ^ 2) * cos a ^ 2 = cos (2*a) := by
    rw [sub_mul,one_mul,← mul_pow,tan_mul_cos ha,cos_two_mul']
  have h₂ : (1 + tan a ^ 2 + 2*j*tan a) * cos a ^ 2 = 1 + j*sin (2*a) := by
    rw [add_mul,add_mul,one_mul,← mul_pow,tan_mul_cos ha,sin_two_mul]
    rw [show 2*j*tan a*cos a^2 = 2*j*(tan a*cos a)*cos a by ring,tan_mul_cos ha]
    linarith [sin_sq_add_cos_sq a]
  rw [← mul_div_mul_right _ _ (pow_ne_zero 2 ha),h₁,h₂]

theorem half_kernel (hx : 0 < x) (hx' : 2*x ≤ 1)
    (ht : t ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    poissonKernel 0 (stripCoordinate (2*(x:ℂ)-1)) (fourier 1 (mirrorPoint (t : BoundaryCircle))) =
      (2 / jacCos t) * leftKernel x (rightArc t / 2) := by
  let a := π * (2*x-1) / 4
  have ha : cos a ≠ 0 := by
    apply (cos_pos_of_mem_Ioo _).ne'
    unfold a
    constructor <;> nlinarith [pi_pos]
  have e : stripCoordinate (2*(x:ℂ)-1) = (tan a : ℂ) := by
    unfold stripCoordinate a
    push_cast
    rfl
  have k : jacCos t * (2 * (cosh (π * (rightArc t/2)) - cos (π*x))) =
      2 * (1 - jacCos t * cos (π*x)) := by
    linear_combination 2 * jacCos_cosh ht
  rw [e,half_kernel_real,half_kernel_trig ha,show 2*a = π*x - π/2 by unfold a; ring,
    cos_sub_pi_div_two,sin_sub_pi_div_two,mul_neg,← sub_eq_add_neg,
    leftKernel,div_mul_div_comm,k,mul_div_mul_left _ _ two_ne_zero]

theorem half_substitution (g : ℝ → ℝ) :
    (∫ t in Set.Ioo (-(1:ℝ)/4) (1/4), (2 / jacCos t) * g (rightArc t / 2)) =
      ∫ u, g u := by
  let s := Set.Ioo (-(1:ℝ)/4) (1/4)
  have bij : Set.BijOn (fun t => rightArc t / 2) s Set.univ := by
    refine ⟨Set.mapsTo_univ _ _,?_,?_⟩
    · exact fun t ht u hu e => rightArc_bij.injOn ht hu (by linarith)
    · intro y _
      obtain ⟨t,ht,e⟩ := rightArc_bij.surjOn (Set.mem_univ (2*y))
      exact ⟨t,ht,by dsimp; rw [e];ring⟩
  have der (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun u => rightArc u / 2) (2 / jacCos t) t := by
    convert (rightArc_deriv t ht).div_const 2 using 1
    ring
  have e := (arc_weighted_substitution (w := fun _ => 1) (h := fun t => 2 / jacCos t)
    measurableSet_Ioo bij der (fun t ht => div_pos (by norm_num) (jacCos_pos t ht))
    (fun _ _ => mul_one _) g).2
  simpa only [smul_eq_mul,one_mul,s] using e

end LieMemory
