import LineFamilies

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter Topology
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {W G H : BoundaryCircle → Space d}
  {f : BoundaryCircle → ℂ}

theorem diskSeries_split (hf : Integrable f circleLaw)
    {z : ℂ} (hz : ‖z‖ < 1) :
    diskSeries f z = (∫ t, f t ∂circleLaw) +
      z * diskSeries (fun t => fourier (-1) t * f t) z := by
  have hi : Integrable (fun t => fourier (-1) t * f t) circleLaw :=
    hf.fourier_smul (-1)
  rw [diskSeries_cauchy hf hz,diskSeries_cauchy hi hz,← integral_const_mul,
    ← integral_add hf ((disk_cauchy_integrable hi hz (-1)).const_mul z)]
  apply integral_congr_ae
  filter_upwards with t
  have h := disk_factor_ne hz (-1) t
  field_simp
  ring

theorem diskSeries_first (hf : Integrable f circleLaw) :
    HasDerivAt (diskSeries f) (fourierCoeff f 1) 0 := by
  let g (t : BoundaryCircle) := fourier (-1) t * f t
  have hi : Integrable g circleLaw := hf.fourier_smul (-1)
  have hg := (diskSeries_analytic hi 0 (by simp)).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0:ℂ)).mul hg).const_add (∫ t, f t ∂circleLaw)
  rw [one_mul,zero_mul,add_zero,diskSeries_zero] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  exact diskSeries_split hf hz

def firstMode (G : BoundaryCircle → Space d) : Space d :=
  Matrix.of fun i j => fourierCoeff (fun t => G t i j) 1

theorem diskMatrix_first (hg : ∀ i j, Integrable (fun t => G t i j) circleLaw) :
    HasDerivAt (diskMatrix G) (firstMode G) 0 := by
  let M : (Fin d → Fin d → ℂ) →L[ℂ] Space d :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have h : HasDerivAt (fun z : ℂ => fun i j => diskSeries (fun t => G t i j) z)
      (fun i j => fourierCoeff (fun t => G t i j) 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact diskSeries_first (hg i j)
  exact M.hasFDerivAt.comp_hasDerivAt 0 h

theorem stripMatrix_first (hg : ∀ i j, Integrable (fun t => G t i j) circleLaw) :
    HasDerivAt (stripMatrix G) (((Real.pi : ℂ)/4) • firstMode G) 0 :=
  (diskMatrix_first hg).scomp_of_eq 0 stripCoordinate_deriv stripCoordinate_zero.symm

theorem diskMatrix_first_entry (hg : ∀ i j, Integrable (fun t => G t i j) circleLaw)
    (i j : Fin d) :
    deriv (diskMatrix G) 0 i j = fourierCoeff (fun t => G t i j) 1 := by
  rw [(diskMatrix_first hg).deriv]
  rfl

theorem stripMatrix_first_entry (hg : ∀ i j, Integrable (fun t => G t i j) circleLaw)
    (i j : Fin d) :
    deriv (stripMatrix G) 0 i j = ((Real.pi : ℂ)/4) * fourierCoeff (fun t => G t i j) 1 := by
  rw [(stripMatrix_first hg).deriv]
  rfl

theorem StripPair.first_mode (h : StripPair W G H a b) :
    deriv (stripMatrix G) 0 = ((Real.pi : ℂ)/4) • firstMode G ∧
    deriv (stripMatrix H) 0 = ((Real.pi : ℂ)/4) • firstMode H :=
  ⟨(stripMatrix_first (fun i j => h.transposed.forward.1 j i)).deriv,
    (stripMatrix_first (fun i j => h.transposed.backward.1 j i)).deriv⟩

end LieMemory
