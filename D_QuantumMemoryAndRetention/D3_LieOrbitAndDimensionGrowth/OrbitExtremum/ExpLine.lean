import LineFamilies

noncomputable section
namespace LieMemory
open MeasureTheory Matrix NormedSpace
open scoped ENNReal MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {D : ℝ → Space d} {B : ℝ}

theorem exp_line_bounds {A : Space d} (ha : A.IsHermitian) (hb : ‖A‖ ≤ B) :
    Real.exp (-B) • (1 : Space d) ≤ exp A ∧ exp A ≤ Real.exp B • (1 : Space d) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
  let _ : NeZero d := ⟨hd⟩
  have hs : IsSelfAdjoint A := ha
  have h (x : ℝ) (hx : x ∈ spectrum ℝ A) : -B ≤ x ∧ x ≤ B := by
    apply abs_le.mp
    exact (spectrum.norm_le_norm_of_mem hx).trans hb
  rw [← CFC.real_exp_eq_normedSpace_exp hs,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨algebraMap_le_cfc Real.exp _ A (fun x hx => Real.exp_le_exp.mpr (h x hx).1)
      Real.continuous_exp.continuousOn hs,
    cfc_le_algebraMap Real.exp _ A (fun x hx => Real.exp_le_exp.mpr (h x hx).2)
      Real.continuous_exp.continuousOn hs⟩

def expLine (hm : Measurable D) (hh : ∀ u, (D u).IsHermitian) (hb : ∀ u, ‖D u‖ ≤ B) :
    LineData d where
  P u := exp (D u)
  a := Real.exp (-B)
  b := Real.exp B
  hm := by
    let _ : NormedAlgebra ℚ (Space d) := .restrictScalars ℚ ℂ _
    exact exp_continuous.measurable.comp hm
  ha := Real.exp_pos _
  hb := Real.exp_pos _
  lo u := (exp_line_bounds (hh u) (hb u)).1
  up u := (exp_line_bounds (hh u) (hb u)).2

def signedData (D : ℝ → Space d) (t : BoundaryCircle) : Space d :=
  if 0 < (fourier 1 t).re then D (boundaryHeight (fourier 1 t))
  else if (fourier 1 t).re < 0 then -D (boundaryHeight (fourier 1 t)) else 0

theorem signedData_measurable (hm : Measurable D) : Measurable (signedData D) := by
  have h : Measurable (fun t : BoundaryCircle => (fourier 1 t).re) :=
    Complex.continuous_re.measurable.comp (fourier 1).continuous.measurable
  have g := hm.comp (boundaryHeight_measurable.comp (fourier (T := 1) 1).continuous.measurable)
  exact Measurable.ite (measurableSet_lt measurable_const h) g
    (Measurable.ite (measurableSet_lt h measurable_const) g.neg measurable_const)

theorem signedData_bound (hb : ∀ u, ‖D u‖ ≤ B) (t : BoundaryCircle) :
    ‖signedData D t‖ ≤ B := by
  unfold signedData
  split
  · exact hb _
  split
  · rw [norm_neg]
    exact hb _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hb 0)

theorem signedData_hermitian (hh : ∀ u, (D u).IsHermitian) (t : BoundaryCircle) :
    (signedData D t).IsHermitian := by
  unfold signedData
  split
  · exact hh _
  split
  · exact (hh _).neg
  · exact Matrix.isHermitian_zero

theorem signedData_memLp (hm : Measurable D) (hb : ∀ u, ‖D u‖ ≤ B) :
    MemLp (signedData D) ∞ circleLaw :=
  MemLp.of_bound (signedData_measurable hm).aestronglyMeasurable B
    (ae_of_all _ (signedData_bound hb))

theorem signedData_smul (c : ℝ) (D : ℝ → Space d) (t : BoundaryCircle) :
    signedData (fun u => c • D u) t = c • signedData D t := by
  unfold signedData
  split
  · rfl
  split
  · rw [smul_neg]
  · rw [smul_zero]

theorem circleData_exp (D : ℝ → Space d) (t : BoundaryCircle) :
    circleData (fun u => exp (D u)) t = exp (signedData D t) := by
  unfold circleData edgeField signedData
  split
  · rfl
  split
  · rw [Matrix.exp_neg]
  · rw [exp_zero]

theorem expLine_circle (hm : Measurable D) (hh : ∀ u, (D u).IsHermitian)
    (hb : ∀ u, ‖D u‖ ≤ B) (t : BoundaryCircle) :
    circleData (expLine hm hh hb).P t = exp (signedData D t) :=
  circleData_exp D t

def expLine_scaled (hm : Measurable D) (hh : ∀ u, (D u).IsHermitian)
    (hb : ∀ u, ‖D u‖ ≤ B) (c : ℝ) : LineData d :=
  expLine (D := fun u => c • D u) (B := |c| * B) (by
    exact (show Continuous (fun A : Space d => c • A) by fun_prop).measurable.comp hm)
    (fun u => by
      change (c • D u)ᴴ = c • D u
      rw [conjTranspose_smul, star_trivial, (hh u).eq])
    (fun u => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb u) (abs_nonneg _))

theorem expLine_scaled_circle (hm : Measurable D) (hh : ∀ u, (D u).IsHermitian)
    (hb : ∀ u, ‖D u‖ ≤ B) (c : ℝ) (t : BoundaryCircle) :
    circleData (expLine_scaled hm hh hb c).P t = exp (c • signedData D t) := by
  rw [← signedData_smul]
  exact circleData_exp (fun u => c • D u) t

end LieMemory
