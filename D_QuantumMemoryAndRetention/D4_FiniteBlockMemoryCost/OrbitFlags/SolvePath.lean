import NormalizedSolve

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {a b : ℝ} {W : BoundaryCircle → Space d}
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : D → BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)} {x : D}

def normalizedEvaluation (d : ℕ) :
    (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) →L[ℂ]
      (Fin d → BoundarySpace (Fiber d)) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℂ (BoundarySpace (Fiber d))
    (circleBase (Fiber d) (unitColumn j))

def normalizedGreen (T : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) :
    BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d) := by
  letI : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  exact toeplitzGreen (strictModes (Fiber d)) T

def normalizedVariation (T : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) :
    (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) →L[ℂ]
      (Fin d → BoundarySpace (Fiber d)) := by
  letI : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  exact (normalizedEvaluation d).comp
    (-ContinuousLinearMap.mulLeftRight ℂ _ (normalizedGreen T)
      (toeplitzMap (strictModes (Fiber d)) T))

theorem normalized_variation_apply (T H : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))
    (j : Fin d) : normalizedVariation T H j =
      -normalizedGreen T (H (normalizedColumn T j)) := rfl

theorem normalized_path_analytic (ha : AnalyticAt ℝ A x)
    (hp : 0 < a) (hl : ∀ f, a * ‖f‖^2 ≤ (⟪f,A x f⟫_ℂ).re) :
    AnalyticAt ℝ (fun u => normalizedColumn (A u)) x := by
  have : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  have h := toeplitz_real_analytic (strictModes (Fiber d)) ha hp hl
  exact (((normalizedEvaluation d).restrictScalars ℝ).analyticAt _).comp h

theorem normalized_path_deriv {J : D →L[ℝ] (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))}
    (ha : HasFDerivAt A J x)
    (hp : 0 < a) (hl : ∀ f, a * ‖f‖^2 ≤ (⟪f,A x f⟫_ℂ).re) :
    HasFDerivAt (fun u => normalizedColumn (A u))
      (((normalizedVariation (A x)).restrictScalars ℝ).comp J) x := by
  have : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  have h := toeplitz_map_deriv (strictModes (Fiber d)) (A x) hp hl
  have e := (normalizedEvaluation d).hasFDerivAt.comp (A x) h
  exact (e.restrictScalars ℝ).comp x ha

theorem normalized_path_lower {T : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}
    (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, T v t = onFiber (W t)ᵀ (v t)) :
    ∀ v, a * ‖v‖^2 ≤ (⟪v,T v⟫_ℂ).re :=
  field_lower hA (hw.transpose.lower.mono fun _ ht => fiber_lower ht)

theorem normalized_path_hasFDerivAt
    {J : D →L[ℝ] (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))}
    (ha : HasFDerivAt A J x) (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A x v t = onFiber (W t)ᵀ (v t)) :
    HasFDerivAt (fun u => normalizedColumn (A u))
      (((normalizedVariation (A x)).restrictScalars ℝ).comp J) x :=
  normalized_path_deriv ha hw.positive (normalized_path_lower hw hA)

theorem normalized_path (ha : AnalyticAt ℝ A x) (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A x v t = onFiber (W t)ᵀ (v t)) :
    AnalyticAt ℝ (fun u => normalizedColumn (A u)) x ∧
      ∀ (v : D) (j : Fin d), fderiv ℝ (fun u => normalizedColumn (A u)) x v j =
        -normalizedGreen (A x) ((fderiv ℝ A x v) (normalizedColumn (A x) j)) := by
  refine ⟨normalized_path_analytic ha hw.positive (normalized_path_lower hw hA),?_⟩
  intro v j
  rw [(normalized_path_hasFDerivAt ha.differentiableAt.hasFDerivAt hw hA).fderiv]
  exact normalized_variation_apply _ _ _

end LieMemory
