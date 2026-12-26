import LineFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace LieMemory
open AddCircle Real

def rightArc (x : ℝ) := boundaryHeight (fourier 1 (x : BoundaryCircle))

def jacCos (x : ℝ) := cos (2 * π * x)

theorem rightArc_character (x : ℝ) :
    fourier 1 (x : BoundaryCircle) = Complex.exp (↑(2 * π * x) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem jacCos_re (x : ℝ) : (fourier 1 (x : BoundaryCircle)).re = jacCos x := by
  rw [rightArc_character,Complex.exp_ofReal_mul_I_re]
  rfl

theorem rightArc_formula (x : ℝ) :
    rightArc x = log ((1 + sin (2*π*x)) / (1 - sin (2*π*x))) / π := by
  rw [rightArc,rightArc_character,boundaryHeight,Complex.exp_ofReal_mul_I_im]

theorem jacCos_pos (x : ℝ) (hx : x ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    0 < jacCos x := by
  apply cos_pos_of_mem_Ioo
  constructor
  · linarith [mul_lt_mul_of_pos_left hx.1 pi_pos]
  · linarith [mul_lt_mul_of_pos_left hx.2 pi_pos]

theorem rightArc_sine (x : ℝ) (hx : x ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    0 < 1 + sin (2*π*x) ∧ 0 < 1 - sin (2*π*x) := by
  have h := sq_pos_of_pos (jacCos_pos x hx)
  unfold jacCos at h
  have ht := sin_sq_add_cos_sq (2*π*x)
  constructor <;> nlinarith

theorem rightArc_deriv (x : ℝ) (hx : x ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    HasDerivAt rightArc (4 / jacCos x) x := by
  obtain ⟨a,b⟩ := rightArc_sine x hx
  have c := jacCos_pos x hx
  unfold jacCos at c
  have d := ((hasDerivAt_id' x).const_mul (2*π)).sin
  have q := (d.const_add 1).div (d.const_sub 1) b.ne'
  have h := (q.log (div_pos a b).ne').div_const π
  rw [show rightArc = fun y => log ((1 + sin (2*π*y))/(1 - sin (2*π*y))) / π
    from funext rightArc_formula]
  convert h using 1
  unfold jacCos
  simp only [Pi.div_apply]
  field_simp
  nlinarith [sin_sq_add_cos_sq (2*π*x)]

theorem rightArc_density (x : ℝ) (hx : x ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    (4 / jacCos x) * rightDensity (rightArc x) = π * jacCos x := by
  obtain ⟨a,b⟩ := rightArc_sine x hx
  have c := jacCos_pos x hx
  unfold jacCos at c
  have eq : cosh (π * rightArc x) + 1 = 2 / cos (2*π*x)^2 := by
    rw [rightArc_formula,mul_div_cancel₀ _ pi_ne_zero,cosh_eq,exp_neg,
      exp_log (div_pos a b),inv_div]
    field_simp
    nlinarith [sin_sq_add_cos_sq (2*π*x)]
  rw [rightDensity,eq,jacCos]
  field_simp
  norm_num

theorem rightArc_bij :
    Set.BijOn rightArc (Set.Ioo (-(1:ℝ)/4) (1/4)) Set.univ := by
  have inc : StrictMonoOn rightArc (Set.Ioo (-(1:ℝ)/4) (1/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x hx => (rightArc_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hi := interior_subset hx
      rw [(rightArc_deriv x hi).deriv]
      exact div_pos (by norm_num) (jacCos_pos x hi)
  refine ⟨Set.mapsTo_univ _ _,inc.injOn,?_⟩
  intro y _
  let z := exp (π*y)
  let t := (z-1)/(z+1)
  have hz : 0 < z := exp_pos _
  have hp : 0 < z + 1 := by positivity
  have h₁ : -1 < t := (lt_div_iff₀ hp).mpr (by linarith)
  have h₂ : t < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have q : (1+t)/(1-t) = z := by
    rw [div_eq_iff (sub_pos.mpr h₂).ne']
    unfold t
    field_simp
    ring
  refine ⟨arcsin t / (2*π),⟨?_,?_⟩,?_⟩
  · rw [lt_div_iff₀ (by positivity : 0 < 2*π)]
    linarith [neg_pi_div_two_lt_arcsin.mpr h₁]
  · rw [div_lt_iff₀ (by positivity : 0 < 2*π)]
    linarith [arcsin_lt_pi_div_two.mpr h₂]
  · rw [rightArc_formula,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),
      sin_arcsin h₁.le h₂.le,q]
    unfold z
    rw [log_exp,mul_div_cancel_left₀ _ pi_ne_zero]

end LieMemory
