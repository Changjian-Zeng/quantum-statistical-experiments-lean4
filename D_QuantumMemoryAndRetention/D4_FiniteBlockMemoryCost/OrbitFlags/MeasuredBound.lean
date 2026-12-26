import SpectralReadout
noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {d n m e : ℕ} {A D q δ : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)

section
open scoped Matrix.Norms.L2Operator
theorem faithful_detects {T N : Matrix ο ο ℂ} (ht : T.PosDef) (hn : 0 ≤ N)
    (h : evaluation T N = 0) : N = 0 := by
  let X := CFC.sqrt T
  let Y := CFC.sqrt N
  have hx : Xᴴ = X := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian.eq
  have hy : Yᴴ = Y := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg N)).isHermitian.eq
  have tx : X * X = T := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr ht.posSemidef)
  have ny : Y * Y = N := CFC.sqrt_mul_sqrt_self _ hn
  have a : X * Y = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    apply Complex.ext
    · rw [conjTranspose_mul,hx,hy,← Matrix.mul_assoc,Matrix.mul_assoc Y X,tx,
        trace_mul_cycle,ny,trace_mul_comm]
      exact h
    exact posSemidef_trace_im_zero (Matrix.posSemidef_conjTranspose_mul_self _)
  have b : Y = 0 := by
    apply ht.isUnit.mul_right_inj.mp
    rw [← tx,Matrix.mul_assoc,a,Matrix.mul_zero,Matrix.mul_zero]
  rw [← ny,b,Matrix.zero_mul]
end

theorem evaluation_support {T N : Matrix ο ο ℂ} (ht : T.PosDef) (hn : 0 ≤ N)
    {Y : Matrix ο ο ℂ} (h : 0 < evaluation Y N) :
    0 < evaluation T N := by
  have b : 0 ≤ evaluation T N :=
    positive_pair (Matrix.nonneg_iff_posSemidef.mpr ht.posSemidef) hn
  refine b.lt_of_ne ?_
  intro he
  rw [faithful_detects ht hn he.symm] at h
  simp [evaluation] at h

open scoped Matrix.Norms.Frobenius

def Rotation.pull (z : Sample e) (i : Fin S.test.outcomes) :=
  (S.U z)ᴴ * S.test.measurement i * S.U z

theorem Rotation.pull_nonneg (z : Sample e) (i : Fin S.test.outcomes) :
    0 ≤ S.pull z i :=
  Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (S.test.positiveEffect i)).conjTranspose_mul_mul_same _)

theorem Rotation.pull_total (z : Sample e) : ∑ i, S.pull z i = 1 := by
  unfold pull
  rw [← Matrix.sum_mul,← Matrix.mul_sum,S.test.complete,Matrix.mul_one,S.unit]

def Rotation.image := ∑ j, S.base j

theorem Rotation.image_state : IsQuantumState S.image := by
  constructor
  · exact Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun j _ => Matrix.nonneg_iff_posSemidef.mpr (S.base_positive j))
  exact (Φ.apply_trace S.R).trans S.state.2

theorem Rotation.pull_trace (T : Matrix ο ο ℂ) (z : Sample e) (i : Fin S.test.outcomes) :
    evaluation T (S.pull z i) =
      evaluation (S.U z * T * (S.U z)ᴴ) (S.test.measurement i) := by
  rw [evaluation,evaluation,pull,← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem Rotation.image_outcome (z : Sample e) (i : Fin S.test.outcomes) :
    S.outcome z i = evaluation S.image (S.pull z i) := by
  rw [S.pull_trace,evaluation,image]
  simp only [Matrix.mul_sum,Matrix.sum_mul,trace_sum,Complex.re_sum]
  rfl

set_option maxHeartbeats 600000 in
theorem Rotation.pull_measurable (T : Matrix ο ο ℂ) (meas : StronglyMeasurable S.U)
    (i : Fin S.test.outcomes) : Measurable (fun z => evaluation T (S.pull z i)) := by
  have tr : Continuous (Matrix.trace : Matrix ο ο ℂ → ℂ) :=
    (Matrix.traceLinearMap ο ℂ ℂ).continuous_of_finiteDimensional
  have mul : Continuous (fun U : Matrix ο ο ℂ =>
      T * (Uᴴ * S.test.measurement i * U)) :=
    continuous_const.mul ((continuous_id.matrix_conjTranspose.mul continuous_const).mul
      continuous_id)
  exact ((Complex.continuous_re.comp (tr.comp mul)).comp_stronglyMeasurable meas).measurable

variable {S} (R : Reconstruction S)
def Reconstruction.Calibrated (T : Matrix ο ο ℂ) :=
  ∀ᵐ z ∂S.law, ∀ i, R.reference z i = evaluation (S.U z * T * (S.U z)ᴴ)
    (S.test.measurement i)

theorem Reconstruction.entropy_bound {T : Matrix ο ο ℂ} (ht : IsFaithfulState T)
    (cal : R.Calibrated T) (meas : StronglyMeasurable S.U) :
    (∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i) ∧
    Integrable R.entropy S.law ∧
    (∫ z, R.entropy z ∂S.law) ≤ traceEntropy S.image T := by
  let _ := S.law_probability
  have law : ∀ᵐ z ∂S.law, ∀ i, R.reference z i = evaluation T (S.pull z i) := by
    filter_upwards [cal] with z h
    intro i
    rw [S.pull_trace,h]
  have support : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i := by
    filter_upwards [law] with z h
    intro i
    rw [h,S.image_outcome]
    exact evaluation_support ht.1 (S.pull_nonneg z i)
  have high : ∀ᵐ z ∂S.law, R.entropy z ≤ traceEntropy S.image T := by
    filter_upwards [law] with z h
    unfold entropy
    rw [funext h,funext (S.image_outcome z)]
    exact measurement_entropy S.image_state.1 ht.1 (S.pull_nonneg z) (S.pull_total z)
      (fun i => evaluation_support ht.1 (S.pull_nonneg z i))
  have low : ∀ᵐ z ∂S.law, 0 ≤ R.entropy z := by
    filter_upwards [R.state,support] with z hz h
    obtain ⟨a,b⟩ := repeated_total R.code R.positive R.total hz
    have bounds := tilt_finite (S.outcome_nonneg z) a h (S.outcome_sum z) b 0 ∅
    simpa [predMass,entropy,reference] using bounds
  have sm : AEStronglyMeasurable R.entropy S.law := by
    let f := fun z => discrepancy (fun i => evaluation S.image (S.pull z i))
      (fun i => evaluation T (S.pull z i))
    have hf : Measurable f := by
      apply Finset.measurable_fun_sum
      intro i _
      have a := S.pull_measurable S.image meas i
      exact a.mul ((a.div (S.pull_measurable T meas i)).log)
    apply hf.aestronglyMeasurable.congr
    filter_upwards [law] with z h
    rw [entropy,funext h,funext (S.image_outcome z)]
  have hi : Integrable R.entropy S.law := by
    apply (integrable_const (traceEntropy S.image T)).mono' sm
    filter_upwards [high,low] with z h h'
    rwa [Real.norm_of_nonneg h']
  refine ⟨support,hi,?_⟩
  simpa using integral_mono_ae hi (integrable_const (traceEntropy S.image T)) high

theorem Reconstruction.trace_accurate {T : Matrix ο ο ℂ} {C : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (ht : IsFaithfulState T) (cal : R.Calibrated T)
    (entropy : traceEntropy S.image T ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16) : S.Accurate := by
  obtain ⟨support,finite,avg⟩ := R.entropy_bound ht cal meas
  exact R.linear_entropy hm hC meas support finite (avg.trans entropy) scale low

end LieMemory
