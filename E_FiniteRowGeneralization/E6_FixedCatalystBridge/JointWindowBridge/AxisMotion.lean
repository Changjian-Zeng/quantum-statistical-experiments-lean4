import PhaseField
import SampleWitness

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {d n m e b : ℕ} {ρ : Space d} {ω : Space b}
  {S : Coordinates (2*e) → ℂ → Space d} {U : Coordinates (2*e) → ℂ → Space b}

def axisInput (n : ℕ) (S : Coordinates (2*e) → ℂ → Space d)
    (U : Coordinates (2*e) → ℂ → Space b) (ρ : Space d) (ω : Space b) (z : Sample e) :=
  productPath n S U z.2 (Complex.I*z.1) * phaseField (jointState n ρ ω) (1-Complex.I*z.1)

def axisOutput (m : ℕ) (S : Coordinates (2*e) → ℂ → Space d)
    (U : Coordinates (2*e) → ℂ → Space b) (ρ : Space d) (ω : Space b) (z : Sample e) :=
  productPath m S U z.2 (Complex.I*z.1) * phaseField (jointState m ρ ω) (-(Complex.I*z.1))

theorem axis_unit (uu : ∀ x (t : ℝ), U x (Complex.I*t) ∈ unitaryGroup (Fin b) ℂ)
    (z : Sample e) : ((boundaryMotion U).uncurry z)ᴴ * (boundaryMotion U).uncurry z = 1 :=
  mem_unitaryGroup_iff'.mp (uu z.2 z.1)

theorem axis_fix (m : ℕ) (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω) (t : ℝ) :
    phaseField (jointState m ρ ω) (-(Complex.I*t)) * jointState m ρ ω *
      (phaseField (jointState m ρ ω) (-(Complex.I*t)))ᴴ = jointState m ρ ω := by
  simpa only [Complex.ofReal_neg, mul_neg] using
    phase_fix (R := jointState m ρ ω) (tensor_reference hρ hω) (-t)

theorem axisOutput_unitary (m : ℕ) (ρ : Space d) (ω : Space b)
    (us : ∀ x (t : ℝ), S x (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ)
    (uu : ∀ x (t : ℝ), U x (Complex.I*t) ∈ unitaryGroup (Fin b) ℂ)
    (z : Sample e) : axisOutput m S U ρ ω z ∈ unitaryGroup (Word d m × Fin b) ℂ := by
  apply (unitaryGroup (Word d m × Fin b) ℂ).mul_mem
  · apply mem_unitaryGroup_iff'.mpr
    have hs : (S z.2 (Complex.I*z.1))ᴴ * S z.2 (Complex.I*z.1) = 1 :=
      mem_unitaryGroup_iff'.mp (us z.2 z.1)
    have hu : (U z.2 (Complex.I*z.1))ᴴ * U z.2 (Complex.I*z.1) = 1 :=
      mem_unitaryGroup_iff'.mp (uu z.2 z.1)
    rw [star_eq_conjTranspose, productPath, conjTranspose_kronecker, ← mul_kronecker_mul,
      tensorPowerMat_conjTranspose, tensorPowerMat_mul, hs, hu, tensorPowerMat_one,
      one_kronecker_one]
  · simpa only [Complex.ofReal_neg, mul_neg] using phase_unitary (jointState m ρ ω) (-z.1)

theorem axisInput_decomposition (n : ℕ) (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (S : Coordinates (2*e) → ℂ → Space d) (U : Coordinates (2*e) → ℂ → Space b)
    (z : Sample e) : axisInput n S U ρ ω z =
      axisOutput n S U ρ ω z * CFC.sqrt (jointState n ρ ω) := by
  have h : IsFaithfulState (jointState n ρ ω) := tensor_reference hρ hω
  rw [axisInput, axisOutput, sub_eq_neg_add, phase_add, phase_one h, Matrix.mul_assoc]

theorem axisInput_trace (n : ℕ) (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (us : ∀ x (t : ℝ), S x (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ)
    (uu : ∀ x (t : ℝ), U x (Complex.I*t) ∈ unitaryGroup (Fin b) ℂ)
    (y : Coordinates (2*e)) (t : ℝ) :
    (axisInput n S U ρ ω (t,y) * (axisInput n S U ρ ω (t,y))ᴴ).trace = 1 := by
  have hr : IsFaithfulState (jointState n ρ ω) := tensor_reference hρ hω
  have he : (CFC.sqrt (jointState n ρ ω))ᴴ = CFC.sqrt (jointState n ρ ω) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  have hu : (axisOutput n S U ρ ω (t,y))ᴴ * axisOutput n S U ρ ω (t,y) = 1 :=
    mem_unitaryGroup_iff'.mp (axisOutput_unitary n ρ ω us uu (t,y))
  rw [axisInput_decomposition n hρ hω, conjTranspose_mul, he, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (CFC.sqrt _) (CFC.sqrt _), CFC.sqrt_mul_sqrt_self _ hr.1.isStrictlyPositive.nonneg,
    trace_mul_cycle, hu, Matrix.one_mul, hr.2]

theorem axis_product_continuous (n : ℕ)
    (cs : Continuous (boundaryMotion S).uncurry)
    (cu : Continuous (boundaryMotion U).uncurry) :
    Continuous (fun z : Sample e => productPath n S U z.2 (Complex.I*z.1)) := by
  apply continuous_matrix
  intro i j
  simp only [productPath, kroneckerMap_apply, tensorPowerMat_apply]
  exact (continuous_finsetProd _ fun k _ => cs.matrix_elem (i.1 k) (j.1 k)).mul
    (cu.matrix_elem i.2 j.2)

theorem axisOutput_continuous (m : ℕ) (ρ : Space d) (ω : Space b)
    (cs : Continuous (boundaryMotion S).uncurry)
    (cu : Continuous (boundaryMotion U).uncurry) : Continuous (axisOutput m S U ρ ω) :=
  (axis_product_continuous m cs cu).mul ((phase_continuous (jointState m ρ ω)).comp
    (show Continuous (fun z : Sample e => -(Complex.I*z.1)) by fun_prop))

theorem axisInput_continuous (n : ℕ) (ρ : Space d) (ω : Space b)
    (cs : Continuous (boundaryMotion S).uncurry)
    (cu : Continuous (boundaryMotion U).uncurry) : Continuous (axisInput n S U ρ ω) :=
  (axis_product_continuous n cs cu).mul ((phase_continuous (jointState n ρ ω)).comp
    (show Continuous (fun z : Sample e => 1-Complex.I*z.1) by fun_prop))

variable (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
  (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
  (cs : Continuous (boundaryMotion S).uncurry)
  (cu : Continuous (boundaryMotion U).uncurry)
  (us : ∀ x (t : ℝ), S x (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ)
  (uu : ∀ x (t : ℝ), U x (Complex.I*t) ∈ unitaryGroup (Fin b) ℂ)

def axisMotion : Motion Φ e where
  R := jointState n ρ ω
  state := (tensor_reference hρ hω).isQuantumState
  U := axisOutput m S U ρ ω
  unit z := mem_unitaryGroup_iff'.mp (axisOutput_unitary m ρ ω us uu z)
  measurable := by
    let _ : TopologicalSpace.PseudoMetrizableSpace
        (Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace
        ((Word d m × Fin b) → (Word d m × Fin b) → ℂ))
    exact (axisOutput_continuous m ρ ω cs cu).stronglyMeasurable

theorem axis_boundary_continuous (y : Coordinates (2*e)) :
    Continuous (fun t => (axisMotion Φ hρ hω cs cu us uu).boundary
      (axisInput n S U ρ ω) (t,y)) := by
  have h : Continuous (fun t : ℝ => (t,y)) := continuous_id.prodMk continuous_const
  have h₁ := (axisOutput_continuous m ρ ω cs cu).comp h
  have h₂ := (axisInput_continuous n ρ ω cs cu).comp h
  refine continuous_const.sub (continuous_finsetSum
    (f := fun j t => (((axisOutput m S U ρ ω (t,y))ᴴ * Φ.kraus j *
      axisInput n S U ρ ω (t,y)) * (Φ.kraus j * CFC.sqrt (jointState n ρ ω))ᴴ).trace.re)
    Finset.univ ?_)
  intro j _
  exact Complex.continuous_re.comp ((((h₁.matrix_conjTranspose.matrix_mul
    (continuous_const (y := Φ.kraus j))).matrix_mul h₂).matrix_mul
      (continuous_const (y := (Φ.kraus j * CFC.sqrt (jointState n ρ ω))ᴴ))).matrix_trace)

end LieMemory
