import MomentConclusion

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

omit [Nonempty D] in
theorem phase_base {c : ℂ} (e : ‖c‖ = 1) (F : Space D → ℝ) :
    (∫ z, F (c • z) ∂baseVol D) = ∫ z, F z ∂baseVol D := by
  let _ := base_haar D
  let A : Sq D := c • (1 : Sq D)
  have d : LinearMap.det (realAction A) = 1 := by
    rw [real_det_normSq, Complex.normSq_eq_norm_sq, show A = c • (1 : Sq D) from rfl,
      Matrix.det_smul, det_one, mul_one, norm_pow, e, one_pow, one_pow]
  have he : MeasurableEmbedding (realAction A) :=
    ((realAction A).equivOfDetNeZero (d.trans_ne one_ne_zero)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have q : (fun z : Space D => c • z) = realAction A := by
    funext z
    exact WithLp.ofLp_injective 2 (by rw [ofLp_smul, realAction_apply, show A = c • (1 : Sq D) from rfl,
      smul_mulVec, one_mulVec])
  change (∫ z, F ((fun y : Space D => c • y) z) ∂baseVol D) = _
  rw [q, ← he.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (d.trans_ne one_ne_zero),
    d, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

omit [DecidableEq D] in
theorem phase_radial {f : (D → ℂ) → ℝ} (h : Continuous f) :
    (∫ z : Space D, Real.exp (-‖z‖^2) * f (rayUnit z) ∂baseVol D) =
      rayMass D * ∫ v, f (shellVec v) ∂shellArea D := by
  have i := (directions_iff h.stronglyMeasurable).mp (shell_int fun z _ => h.continuousAt)
  let F := fun z : Space D => Real.exp (-‖z‖^2) * f (rayUnit z)
  have q (v : Shell D) (r : ℝ) (p : 0 < r) :
      F (r • v.val) = Real.exp (-(r^2)) * f (shellVec v) := by
    unfold F
    rw [ray_unit_shell v p, norm_smul, Real.norm_of_nonneg p.le,
      show ‖v.val‖ = 1 by simp, mul_one]
  have a := (shell_radial (q := fun _ => 1) (s := fun v => f (shellVec v))
    (shell_integrable i q) (fun _ => one_pos) (by intro v r p; rw [one_mul]; exact q v r p)).2
  simpa only [one_pow,div_one] using a

theorem phase_real {c : ℂ} (e : ‖c‖ = 1) {f : (D → ℂ) → ℝ} (h : Continuous f) :
    (∫ z, f (c • z) ∂directions D) = ∫ z, f z ∂directions D := by
  have k : Continuous (fun z => f (c • z)) := by fun_prop
  rw [directions_eval k.stronglyMeasurable, directions_eval h.stronglyMeasurable]
  congr 1
  apply mul_left_cancel₀ (ray_mass_pos D).ne'
  rw [← phase_radial k, ← phase_radial h, ← phase_base e (fun z : Space D =>
    Real.exp (-‖z‖^2) * f (rayUnit z))]
  simp only [rayUnit, norm_smul, e, one_mul, ofLp_smul, smul_comm c]

theorem phase_complex {c : ℂ} (e : ‖c‖ = 1) {f : (D → ℂ) → ℂ} (h : Continuous f) :
    (∫ z, f (c • z) ∂directions D) = ∫ z, f z ∂directions D := by
  have k : Continuous (fun z => f (c • z)) := by fun_prop
  have a := shell_int (f := f) fun z _ => h.continuousAt
  have b := shell_int (f := fun z => f (c • z)) fun z _ => k.continuousAt
  apply Complex.ext
  · exact (integral_re b).symm.trans ((phase_real e (Complex.continuous_re.comp h)).trans
      (integral_re a))
  · exact (integral_im b).symm.trans ((phase_real e (Complex.continuous_im.comp h)).trans
      (integral_im a))

end SphereCalculus
#print axioms SphereCalculus.phase_base
#print axioms SphereCalculus.phase_radial
#print axioms SphereCalculus.phase_real
#print axioms SphereCalculus.phase_complex
