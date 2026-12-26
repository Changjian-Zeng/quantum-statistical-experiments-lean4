import FirstMode

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {W G H : BoundaryCircle → Space d}
  {f : Fin d → BoundarySpace (Fiber d)}

def modeRead (d : ℕ) : (Fin d → BoundarySpace (Fiber d)) →L[ℂ] Space d :=
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  M.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ((innerSL ℂ (circleBase (Fiber d) (unitColumn j))).comp (boundaryShift (-1))).comp
      (ContinuousLinearMap.proj i))

theorem modeRead_apply (f : Fin d → BoundarySpace (Fiber d)) (i j : Fin d) :
    modeRead d f i j = ⟪circleBase (Fiber d) (unitColumn j),boundaryShift (-1) (f i)⟫_ℂ :=
  rfl

theorem modeRead_eq (hf : ∀ᵐ t ∂circleLaw, boundaryColumns f t = (H t)ᵀ) :
    modeRead d f = firstMode H := by
  apply Matrix.ext
  intro i j
  rw [modeRead_apply,shift_integral,firstMode,Matrix.of_apply,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [hf,circle_base_ae (unitColumn j)] with t ht hj
  rw [hj,column_inner,smul_eq_mul]
  exact congrArg (fourier (-1) t * ·) (congrArg (fun m : Space d => m j i) ht)

theorem StripPair.deriv_modeRead (h : StripPair W G H a b)
    (hf : ∀ᵐ t ∂circleLaw, boundaryColumns f t = (H t)ᵀ) :
    deriv (stripMatrix G) 0 = (-(Real.pi : ℂ)/4) • modeRead d f := by
  have hg := (h.forward 0 (by simp)).differentiableAt.hasDerivAt
  have hh := (h.backward 0 (by simp)).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun _ : ℂ => (1 : Space d))
      (deriv (stripMatrix G) 0 * stripMatrix H 0 +
       stripMatrix G 0 * deriv (stripMatrix H) 0) 0 := by
    apply (hg.mul hh).congr_of_eventuallyEq
    have ct : Continuous (fun z : ℂ => |z.re|) := Complex.continuous_re.abs
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds (show |(0:ℂ).re| < 1 by simp))]
      with z hz
    exact (h.unit z hz).1.symm
  have e := hd.unique (hasDerivAt_const (0:ℂ) (1 : Space d))
  rw [h.origin.2,h.origin.1,Matrix.mul_one,Matrix.one_mul,add_eq_zero_iff_eq_neg] at e
  rw [e,h.first_mode.2,modeRead_eq hf,neg_div,neg_smul]

end LieMemory
