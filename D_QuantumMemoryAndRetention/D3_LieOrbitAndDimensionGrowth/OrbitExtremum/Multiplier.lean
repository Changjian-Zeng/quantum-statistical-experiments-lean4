import LineFamilies

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

theorem field_bound_ae (W : Lp (Space d) ∞ circleLaw) :
    ∀ᵐ t ∂circleLaw, ∀ v, ‖onFiber (W t) v‖ ≤ ‖W‖ * ‖v‖ := by
  have hb : ∀ᵐ t ∂circleLaw, ‖W t‖ ≤ ‖W‖ := ae_le_lpNorm_exponent_top (Lp.memLp W)
  filter_upwards [hb] with t ht
  intro v
  exact ((onFiber (W t)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem multiplier_exists (W : Lp (Space d) ∞ circleLaw) :
    ∃ A : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d),
      ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t) (v t) := by
  let L : Space d →ₗ[ℂ] (Fiber d →L[ℂ] Fiber d) :=
    { toFun := onFiber
      map_add' := map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      map_smul' := map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) }
  have hc : Continuous (onFiber (d := d)) := L.continuous_of_finiteDimensional
  exact lift_field (W := fun t => onFiber (W t))
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable W)) (field_bound_ae W)

def multiplierLinear (d : ℕ) : Lp (Space d) ∞ circleLaw →ₗ[ℂ]
    (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) where
  toFun W := (multiplier_exists W).choose
  map_add' W Y := by
    apply ContinuousLinearMap.ext
    intro v
    rw [_root_.add_apply]
    apply Lp.ext
    filter_upwards [(multiplier_exists (W + Y)).choose_spec v, Lp.coeFn_add W Y,
      Lp.coeFn_add ((multiplier_exists W).choose v) ((multiplier_exists Y).choose v),
      (multiplier_exists W).choose_spec v, (multiplier_exists Y).choose_spec v]
      with t ht he hf hw hy
    rw [ht, he, Pi.add_apply, hf, Pi.add_apply, hw, hy]
    unfold onFiber
    rw [map_add, _root_.add_apply]
  map_smul' c W := by
    apply ContinuousLinearMap.ext
    intro v
    rw [RingHom.id_apply, _root_.smul_apply]
    apply Lp.ext
    filter_upwards [(multiplier_exists (c • W)).choose_spec v, Lp.coeFn_smul c W,
      Lp.coeFn_smul c ((multiplier_exists W).choose v), (multiplier_exists W).choose_spec v]
      with t ht he hf hw
    rw [ht, he, Pi.smul_apply, hf, Pi.smul_apply, hw]
    unfold onFiber
    rw [map_smul, _root_.smul_apply]

theorem multiplier_bound (W : Lp (Space d) ∞ circleLaw) :
    ‖multiplierLinear d W‖ ≤ ‖W‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(multiplier_exists W).choose_spec v, field_bound_ae W] with t ht hb
  change ‖(multiplier_exists W).choose v t‖ ≤ _
  rw [ht]
  exact hb _

def circleMultiplier (d : ℕ) : Lp (Space d) ∞ circleLaw →L[ℂ]
    (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) :=
  (multiplierLinear d).mkContinuous 1 (fun W => by rw [one_mul]; exact multiplier_bound W)

theorem circleMultiplier_ae (W : Lp (Space d) ∞ circleLaw) (v : BoundarySpace (Fiber d)) :
    ∀ᵐ t ∂circleLaw, circleMultiplier d W v t = onFiber (W t) (v t) :=
  (multiplier_exists W).choose_spec v

theorem circleMultiplier_norm (W : Lp (Space d) ∞ circleLaw) :
    ‖circleMultiplier d W‖ ≤ ‖W‖ := multiplier_bound W

theorem circleMultiplier_opNorm (d : ℕ) : ‖circleMultiplier d‖ ≤ 1 :=
  (circleMultiplier d).opNorm_le_bound zero_le_one fun W => by
    rw [one_mul]
    exact circleMultiplier_norm W

def fiberTranspose (d : ℕ) : Space d →L[ℂ] Space d :=
  LinearMap.toContinuousLinearMap
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap

def circleTranspose (d : ℕ) : Lp (Space d) ∞ circleLaw →L[ℂ] Lp (Space d) ∞ circleLaw :=
  (fiberTranspose d).compLpL ∞ circleLaw

theorem circleTranspose_ae (W : Lp (Space d) ∞ circleLaw) :
    ∀ᵐ t ∂circleLaw, circleTranspose d W t = (W t)ᵀ :=
  (fiberTranspose d).coeFn_compLp W

def circleMultiplier_transpose (d : ℕ) : Lp (Space d) ∞ circleLaw →L[ℂ]
    (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) :=
  (circleMultiplier d).comp (circleTranspose d)

theorem circleMultiplier_transpose_ae (W : Lp (Space d) ∞ circleLaw)
    (v : BoundarySpace (Fiber d)) :
    ∀ᵐ t ∂circleLaw, circleMultiplier_transpose d W v t = onFiber ((W t)ᵀ) (v t) := by
  filter_upwards [circleMultiplier_ae (circleTranspose d W) v, circleTranspose_ae W]
    with t ht he
  rw [circleMultiplier_transpose, ContinuousLinearMap.comp_apply, ht, he]

end LieMemory
