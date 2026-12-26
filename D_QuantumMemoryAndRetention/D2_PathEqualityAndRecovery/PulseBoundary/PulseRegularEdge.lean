import PulseExtension
import PulseAxisLimit
import QuantumCommon.PulseEquivalence
import AnchorField

noncomputable section
namespace QuantumCommon
open LieMemory Matrix MeasureTheory Filter Topology NormedSpace Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder

variable {d : ℕ}

theorem pulse_right_form {z : ℂ} (hz : z.re = 1) : z = 1 + Complex.I * z.im := by
  simpa only [hz,Complex.ofReal_one,mul_comm] using z.re_add_im.symm

theorem pulse_closed_cases {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    |z.re| < 1 ∨ z.re = 1 := by
  change z.re ∈ Set.Icc (0:ℝ) 1 at hz
  rw [abs_of_nonneg hz.1]
  exact hz.2.lt_or_eq

theorem pulse_bound_closure {F : ℂ → Space d} {B : ℝ}
    (hi : ∀ z : ℂ, |z.re| < 1 → ∀ i j, ‖F z i j‖ ≤ B)
    (hc : ∀ u : ℝ, ContinuousAt F (1 + Complex.I * u)) :
    ∀ z ∈ verticalClosedStrip 0 1, ∀ i j, ‖F z i j‖ ≤ B := by
  intro z hz i j
  rcases pulse_closed_cases hz with h | h
  · exact hi z h i j
  rw [pulse_right_form h]
  let E := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hlim := ((E.continuous.continuousAt.comp (hc z.im)).norm).continuousWithinAt
    (s := stripCone (1 + Complex.I * z.im) 1)
  have := strip_right_neBot z.im
  apply le_of_tendsto hlim.tendsto
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact hi w hw.1 i j

variable (S : LineData d)

theorem pulse_extended_unit (hc : ContDiff ℝ 1 S.P)
    (z : ℂ) (hz : z ∈ verticalStrip (-1) 1 ∪ verticalClosedStrip 0 1) :
    IsUnit (pulseExtension S z) := by
  have hs : |z.re| < 1 ∨ z.re = 1 :=
    hz.elim (fun h => Or.inl (abs_lt.mpr h)) pulse_closed_cases
  rcases hs with h | h
  · rw [pulse_extension_interior S h]
    exact IsUnit.of_mul_eq_one _ (S.pair.unit z h).1
  rw [pulse_right_form h]
  have hp := (fiber_pos S.ha (S.lo z.im)).isUnit
  rw [← pulse_boundary_value S hc] at hp
  exact (IsUnit.mul_iff.mp hp).1

theorem pulse_extended_regular (hc : ContDiff ℝ 1 S.P) :
    pulseRegular (verticalStrip (-1) 1) (pulseExtension S) := by
  refine ⟨?_,?_,Real.sqrt |max 1 (max S.b S.a⁻¹)|,
    pulse_bound_closure ?_ (pulse_extension_edge S hc)⟩
  · intro i j z hz
    let E := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact (E.analyticAt _).comp (pulse_extension_analytic S (z := z) (abs_lt.mpr hz))
  · intro i j z hz
    let E := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    have h : ContinuousAt (pulseExtension S) z := by
      rcases pulse_closed_cases hz with h | h
      · exact (pulse_extension_analytic S h).continuousAt
      rw [pulse_right_form h]
      exact pulse_extension_edge S hc _
    exact (E.continuous.continuousAt.comp h).continuousWithinAt
  · intro z hz i j
    rw [pulse_extension_interior S hz]
    exact (S.pair.bounded z hz i j).1

theorem pulse_extended_inverse (hc : ContDiff ℝ 1 S.P) :
    pulseRegular (verticalStrip (-1) 1) (fun z => (pulseExtension S z)⁻¹) := by
  apply (pulse_extended_regular S hc).inv (pulse_extended_unit S hc)
  refine ⟨Real.sqrt (min 1 (min S.a S.b⁻¹))⁻¹,pulse_bound_closure ?_ ?_⟩
  · intro z hz i j
    rw [pulse_extension_interior S hz,Matrix.inv_eq_right_inv (S.pair.unit z hz).1]
    exact (S.pair.bounded z hz i j).2
  · intro u
    have hu := pulse_extended_unit S hc (1 + Complex.I * u)
      (Or.inr (by simp [verticalClosedStrip]))
    exact (pulse_inverse_analytic hu).continuousAt.comp (pulse_extension_edge S hc u)

def pulseAnchored (H : Space d) (z : ℂ) :=
  exp ((z/2) • H) * pulseExtension S z

def pulseSlope (H : Space d) := (2:ℂ) • deriv (pulseAnchored S H) 0

theorem pulse_anchored_interior (H : Space d) {z : ℂ} (hz : |z.re| < 1) :
    pulseAnchored S H z = anchorField H (fun _ : Unit => S) () z := by
  rw [pulseAnchored,pulse_extension_interior S hz,anchorField,lineField,
    ← Complex.coe_smul,smul_smul]
  norm_num [div_eq_mul_inv]

theorem pulse_anchored_factor {H : Space d} (hh : star H = H) (hc : ContDiff ℝ 1 S.P) :
    PulseFactor (verticalStrip (-1) 1) (pulseAnchored S H) (pulseSlope S H) := by
  let _ : NormedAlgebra ℚ (Space d) := .restrictScalars ℚ ℂ _
  have h := (pulseRegular.half hh).mul (pulse_extended_regular S hc)
  refine ⟨h,⟨_,(pulse_extended_inverse S hc).mul (pulseRegular.negHalf hh),?_⟩,?_,?_,?_⟩
  · intro z hz
    have hu := pulse_extended_unit S hc z (Or.inr hz)
    rw [pulseAnchored,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (pulseExtension S z)⁻¹,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one,← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _),
      ← add_smul,neg_div,add_neg_cancel,zero_smul,exp_zero]
  · rw [pulse_anchored_interior S H (by simp)]
    exact (anchor_normalized H (fun _ : Unit => S) ()).1
  · rw [pulseSlope,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    exact (h.analytic 0 (by simp [verticalStrip])).differentiableAt.hasDerivAt
  · intro t
    rw [mul_comm (t:ℂ),pulse_anchored_interior S H (by simp)]
    exact mem_unitaryGroup_iff'.mp (anchor_unitary hh (fun _ : Unit => S) () t)

theorem pulse_anchored_tip (H : Space d) {K : Set ℝ} (hk : IsCompact K)
    (hs : ∀ u ∉ K, S.P u = 1) :
    ∃ R : ℝ → Space d, AnalyticAt ℝ R 0 ∧ ∀ᶠ t : ℝ in atTop,
      exp (-(t*Complex.I/2) • H) * pulseAnchored S H (t*Complex.I) =
      R (Real.exp (-Real.pi*t/2)) := by
  let _ : NormedAlgebra ℚ (Space d) := .restrictScalars ℚ ℂ _
  have ha : AnalyticAt ℝ (continued S) (pulseAxisCoordinate 0) := by
    rw [pulse_axis_end]
    exact (continued_analytic hk hs (arcSupport_not_I K)).restrictScalars
  refine ⟨_,ha.comp pulse_axis_analytic,Eventually.of_forall fun t => ?_⟩
  rw [pulseAnchored,← Matrix.mul_assoc,
    ← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _),
    ← add_smul,neg_add_cancel,zero_smul,exp_zero,Matrix.one_mul,
    pulse_extension_interior S (by simp),stripMatrix,Function.comp_apply,← pulse_axis_value]
  exact (continued_inside S (stripCoordinate_norm (z := t*Complex.I) (by simp))).symm

end QuantumCommon
