import TraceFamily

noncomputable section
namespace LieMemory
open Matrix MeasureTheory NormedSpace AddCircle
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem radial_velocity (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ x u, (S x).P u = exp (D x u)) (x : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => doubledField (lineField S) (r • x))
      (((Real.pi : ℂ)/2) • firstMode (fun t =>
        ((S (s • x)).forward t)ᴴ * signedData (D x) t * ((S (s • x)).backward t)ᴴ)) s := by
  obtain ⟨A,hA⟩ := log_multiplier D hm hb
  let T (r : ℝ) := S (r • x)
  let M (r : ℝ) := exp (r • A x)
  let W (t) := circleData (T s).P t
  let Y (t) := W t * signedData (D x) t
  have ma : AnalyticAt ℝ M s :=
    (exp_analytic (𝕂 := ℝ) _).comp (f := fun r : ℝ => r • A x)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (A x)).analyticAt s)
  have mv (r : ℝ) (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, M r v t = onFiber (circleData (T r).P t)ᵀ (v t) := by
    filter_upwards [operator_exp_transpose_ae (hA (r • x)) v] with t ht
    rw [show (T r).P = (fun u => exp (D (r • x) u)) from funext (hs (r • x)),
      circleData_exp,← ht,map_smul]
  have md : fderiv ℝ M s 1 = A x * M s := by
    have h : HasDerivAt M (A x * M s) s := hasDerivAt_exp_smul_const' _ _
    rw [h.hasFDerivAt.fderiv]
    simp
  have mj (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, fderiv ℝ M s 1 v t = onFiber (Y t)ᵀ (v t) := by
    rw [md]
    filter_upwards [hA x (M s v),mv s v] with t ht he
    change A x (M s v) t = _
    rw [ht,he]
    unfold Y W
    rw [transpose_mul,onFiber,onFiber,onFiber,map_mul]
    rfl
  have e := weighted_response (S := T) (y := 1) (Y := Y) ma mv mj
  have hf : HasDerivAt (doubledField (lineField T))
      (fderiv ℝ (doubledField (lineField T)) s 1) s :=
    (line_response ma mv).1.differentiableAt.hasFDerivAt.hasDerivAt
  rw [e] at hf
  have v : firstMode (fun t => (T s).backward t * Y t * ((T s).backward t)ᴴ) =
      firstMode (fun t => ((T s).forward t)ᴴ * signedData (D x) t * ((T s).backward t)ᴴ) := by
    apply Matrix.ext
    intro i j
    rw [firstMode,firstMode,Matrix.of_apply,Matrix.of_apply]
    refine congrFun (fourierCoeff_congr_ae ?_) 1
    filter_upwards [(T s).pair.boundary] with t ht
    unfold Y W
    rw [← ht.2.2,← Matrix.mul_assoc,← Matrix.mul_assoc,ht.2.1,Matrix.one_mul]
  rw [v] at hf
  exact hf

end LieMemory
