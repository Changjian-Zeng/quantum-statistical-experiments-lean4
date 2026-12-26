import ShearVolume

noncomputable section
namespace SphereCalculus
open Matrix QCert SphereMoments MeasureTheory WithLp
open scoped ComplexOrder

variable {D : Type} [Fintype D] {x y : D → ℂ}

theorem mass_pos {z : D → ℂ} (n : z ≠ 0) : 0 < massSq z :=
  (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr n)).1

theorem shear_smul (x y : D → ℂ) (a : ℂ) (z : D → ℂ) (r : ℝ) :
    shear x y a (r • z) = r • shear x y a z := by
  rw [shear, shear, ← Complex.coe_smul, dotProduct_smul, smul_eq_mul, mul_left_comm,
    ← Complex.coe_smul, smul_add, smul_smul]

theorem mass_sq_smul (z : D → ℂ) (r : ℝ) : massSq (r • z) = r^2 * massSq z := by
  rw [massSq, massSq, ← Complex.coe_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

theorem ray_scaled (z : Space D) : rayUnit z = scaledDir z.ofLp := by
  rw [rayUnit, scaledDir, massSq, ray_norm]

theorem shear_shell_ne (h : FramePair x y) (a : ℂ) (v : Shell D) :
    shear x y a (shellVec v) ≠ 0 := by
  apply shear_ne h a
  intro e
  have q := shell_one v
  simp [e] at q

theorem shear_shell_eval (D : Type) [Fintype D] (f : (D → ℂ) → ℝ) :
    (∫ z, f z ∂directions D) =
      (areaMass D).toReal⁻¹ • ∫ v, f (shellVec v) ∂shellArea D := by
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have em : MeasurableEmbedding (shellVec (D := D)) :=
    shell_continuous.measurableEmbedding (fun _ _ eq => Subtype.ext (congrArg (WithLp.toLp 2) eq))
  rw [directions, integral_smul_measure, ENNReal.toReal_inv, em.integral_map]

theorem shear_shell_integrable (h : FramePair x y) (a : ℂ) {f : (D → ℂ) → ℝ}
    (b : ∀ z, z ≠ 0 → ContinuousAt f z) :
    Integrable (fun v => f (scaledDir (shear x y a (shellVec v)))) (shellArea D) := by
  let _ := shell_finite D
  let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have c : Continuous (fun v : Shell D => shear x y a (shellVec v)) := by
    unfold shear
    exact shell_continuous.add
      ((continuous_const.mul (continuous_const.dotProduct shell_continuous)).smul continuous_const)
  have p : Continuous (fun v : Shell D => scaledDir (shear x y a (shellVec v))) := by
    have q : Continuous (fun v : Shell D => massSq (shear x y a (shellVec v))) :=
      Complex.continuous_re.comp (c.star.dotProduct c)
    exact (q.sqrt.inv₀ fun v => (Real.sqrt_pos.mpr (mass_pos (shear_shell_ne h a v))).ne').smul c
  have t : Continuous (fun v : Shell D => f (scaledDir (shear x y a (shellVec v)))) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    have n := shear_shell_ne h a v
    have u : scaledDir (shear x y a (shellVec v)) ≠ 0 :=
      smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (mass_pos n)).ne') n
    exact (b _ u).comp (f := fun w : Shell D => scaledDir (shear x y a (shellVec w)))
      p.continuousAt
  rw [← integrableOn_univ]
  exact t.continuousOn.integrableOn_compact isCompact_univ

theorem shear_integrable [DecidableEq D] (h : FramePair x y) (a : ℂ) (F : Space D → ℝ) :
    Integrable (fun z : Space D => F (toLp 2 (shear x y a z.ofLp))) (baseVol D) ↔
      Integrable F (baseVol D) := by
  let _ := base_haar D
  let A : Sq D := 1 + a • vecMulVec y (star x)
  have d : LinearMap.det (realAction A) = 1 := by
    rw [real_det_normSq, show A.det = 1 from shear_det h a, Complex.normSq_one]
  have ne := d.trans_ne one_ne_zero
  have he : MeasurableEmbedding (realAction A) :=
    ((realAction A).equivOfDetNeZero ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have q (z : Space D) : toLp 2 (shear x y a z.ofLp) = realAction A z := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toLp, realAction_apply]
    unfold A shear
    rw [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    funext i
    change z.ofLp i + a * (star x ⬝ᵥ z.ofLp) * y i =
      z.ofLp i + a * (y i * (star x ⬝ᵥ z.ofLp))
    ring
  simp_rw [q]
  change Integrable (F ∘ realAction A) (baseVol D) ↔ _
  rw [← he.integrable_map_iff, Measure.map_linearMap_addHaar_eq_smul_addHaar _ ne, d,
    inv_one, abs_one, ENNReal.ofReal_one, one_smul]

theorem shear_change [Nonempty D] [DecidableEq D] (h : FramePair x y) (a : ℂ)
    {f : (D → ℂ) → ℝ} (b : ∀ z, z ≠ 0 → ContinuousAt f z) :
    (∫ z, f (scaledDir (shear x y a z)) ∂directions D) =
      ∫ z, f z / massSq (shear x y (-a) z) ^ Fintype.card D ∂directions D := by
  let F := fun z : Space D => Real.exp (-(massSq (shear x y (-a) z.ofLp))) * f (rayUnit z)
  let G := fun z : Space D => F (toLp 2 (shear x y a z.ofLp))
  let S := fun v : Shell D => f (scaledDir (shear x y a (shellVec v)))
  have r (v : Shell D) (t : ℝ) (p : 0 < t) :
      G (t • v.val) = Real.exp (-(t^2)) * S v := by
    have o : massSq v.val.ofLp = 1 := by
      change (star (shellVec v) ⬝ᵥ shellVec v).re = 1
      rw [shell_one, Complex.one_re]
    unfold G F S
    rw [ofLp_toLp, shear_cancel h, ofLp_smul, mass_sq_smul, o, mul_one, shear_smul,
      toLp_smul, ray_unit_scale _ p, ray_scaled, ofLp_toLp]
    rfl
  have bG : Integrable G (baseVol D) := shell_integrable (shear_shell_integrable h a b) r
  have bF := (shear_integrable h a F).mp bG
  have l := (shell_radial (q := fun _ => 1) (s := S) bG (fun _ => one_pos)
    (fun v t p => by rw [one_mul]; exact r v t p)).2
  simp only [one_pow, div_one] at l
  have k := (shell_radial (q := fun v => massSq (shear x y (-a) (shellVec v)))
    (s := fun v => f (shellVec v)) bF (fun v => mass_pos (shear_shell_ne h (-a) v)) (by
      intro v t p
      unfold F
      rw [ray_unit_shell v p, ofLp_smul, shear_smul, mass_sq_smul, mul_comm (t^2)]
      rfl)).2
  rw [shear_shell_eval, shear_shell_eval]
  apply congrArg ((areaMass D).toReal⁻¹ • ·)
  apply mul_left_cancel₀ (ray_mass_pos D).ne'
  exact l.symm.trans ((shear_base h a F).trans k)

end SphereCalculus

#print axioms SphereCalculus.mass_pos
#print axioms SphereCalculus.shear_smul
#print axioms SphereCalculus.mass_sq_smul
#print axioms SphereCalculus.ray_scaled
#print axioms SphereCalculus.shear_shell_ne
#print axioms SphereCalculus.shear_shell_eval
#print axioms SphereCalculus.shear_shell_integrable
#print axioms SphereCalculus.shear_integrable
#print axioms SphereCalculus.shear_change
