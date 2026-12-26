import CauchyDomain

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Metric
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace

theorem jump_read (d : ℕ) {C : Set ℂ} {z : ℂ} (hc : IsCompact C) (hz : z ∉ C) :
    ∃ L : (Fin d → BoundarySpace (Fiber d)) →L[ℝ] Space d,
      ∀ (f : Fin d → BoundarySpace (Fiber d)) (J : BoundaryCircle → Space d),
        Integrable J circleLaw →
        (∀ᵐ t ∂circleLaw, fourier 1 t ∉ C → J t = 0) →
        (∀ᵐ t ∂circleLaw, boundaryColumns f t = ((J t)ᴴ)ᵀ) →
        L f = cauchyField J z := by
  classical
  obtain ⟨r,hr,h⟩ := cauchy_kernel_bound hc hz
  let K (t : BoundaryCircle) :=
    if fourier 1 t ∈ C then (1 - fourier (-1) t * z)⁻¹ else 0
  have hk : MemLp K 2 circleLaw := by
    have hm : Measurable K :=
      Measurable.ite (hc.isClosed.measurableSet.preimage (fourier 1).continuous.measurable)
        (by fun_prop) measurable_const
    apply MemLp.of_bound hm.aestronglyMeasurable r⁻¹
    filter_upwards with t
    unfold K
    split
    · exact (h z (mem_ball_self hr) t ‹_›).2
    · rw [norm_zero]
      positivity
  have hv (i : Fin d) : MemLp (fun t => K t • unitColumn i) 2 circleLaw :=
    hk.smul (memLp_top_const _)
  let v (i : Fin d) : BoundarySpace (Fiber d) := (hv i).toLp _
  let e (i : Fin d) : BoundarySpace (Fiber d) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ (v i)).restrictScalars ℝ)
  let M : (Fin d → Fin d → ℂ) →L[ℝ] Space d :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  let L : (Fin d → BoundarySpace (Fiber d)) →L[ℝ] Space d :=
    M.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (e i).comp (ContinuousLinearMap.proj j))
  refine ⟨L,?_⟩
  intro f J hj hs hf
  apply Matrix.ext
  intro i j
  let a : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  change conj ⟪v i,f j⟫_ℂ =
    a (∫ t, (1 - fourier (-1) t * z)⁻¹ • J t ∂circleLaw)
  rw [inner_conj_symm,L2.inner_def,← a.integral_comp_comm (cauchyField_integrable hj hc hs hz)]
  apply integral_congr_ae
  filter_upwards [hs,hf,(hv i).coeFn_toLp] with t ht he hu
  have he' : f j t i = conj (J t i j) := congrArg (fun A : Space d => A i j) he
  change ⟪f j t,v i t⟫_ℂ = (1 - fourier (-1) t * z)⁻¹ * J t i j
  change v i t = K t • unitColumn i at hu
  rw [hu,inner_smul_right,← inner_conj_symm (f j t),column_inner,he',
    starRingEnd_self_apply]
  by_cases ht' : fourier 1 t ∈ C
  · rw [show K t = (1 - fourier (-1) t * z)⁻¹ from ite_eq_left ht']
  · simp [ht ht']

end LieMemory
