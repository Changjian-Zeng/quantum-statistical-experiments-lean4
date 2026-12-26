import MeasuredEntropy
noncomputable section
namespace LieMemory
open Matrix Module MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {d n m e : ℕ} {A D q δ : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)

def Rotation.outcome (z : Sample e) (i : Fin S.test.outcomes) :=
  ∑ j, (S.part z j * S.test.measurement i).trace.re

def Rotation.missed (z : Sample e) : Set (Fin S.test.outcomes) :=
  {i | z ∉ S.test.event i}

theorem Rotation.law_probability : IsProbabilityMeasure S.law := by
  let _ := S.test.parameterLaw
  let _ := S.test.timeLaw
  unfold law
  infer_instance

theorem Rotation.outcome_nonneg (z : Sample e) (i : Fin S.test.outcomes) :
    0 ≤ S.outcome z i := Finset.sum_nonneg fun j _ =>
  positive_pair (Matrix.nonneg_iff_posSemidef.mpr
    ((S.base_positive j).mul_mul_conjTranspose_same _)) (S.test.positiveEffect i)

theorem Rotation.outcome_sum (z : Sample e) :
    ∑ i, S.outcome z i = 1 := by
    unfold outcome
    rw [Finset.sum_comm,← S.total]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,S.test.complete,
      Matrix.mul_one,S.trace_part]

theorem Rotation.approve_eq (z : Sample e) :
    S.approve z = ∑ i, (S.test.event i).indicator (fun y => S.outcome y i) z := by
  unfold approve Acceptance.selected
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z ∈ S.test.event i
  · simp only [Set.indicator_of_mem h]
    rfl
  simp [Set.indicator_of_notMem h]

theorem Rotation.missed_eq (z : Sample e) :
    predMass (S.missed z) (S.outcome z) = 1 - S.approve z := by
  rw [eq_sub_iff_add_eq,S.approve_eq,← S.outcome_sum z,predMass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z ∈ S.test.event i <;> simp [missed,Set.indicator,h]

theorem Rotation.approve_bounds (z : Sample e) : 0 ≤ S.approve z ∧ S.approve z ≤ 1 := by
  have a := S.test.selected_bounds z
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      positive_pair (Matrix.nonneg_iff_posSemidef.mpr
        ((S.base_positive j).mul_mul_conjTranspose_same _)) a.1
  rw [← S.total]
  apply Finset.sum_le_sum
  intro j _
  have b := pair_mono a.2 (Matrix.nonneg_iff_posSemidef.mpr
    ((S.base_positive j).mul_mul_conjTranspose_same (S.U z)))
  rw [Matrix.one_mul,trace_mul_comm] at b
  exact b.trans_eq (S.trace_part z j)

set_option maxHeartbeats 650000 in
theorem Rotation.approve_integrable (meas : StronglyMeasurable S.U) :
    Integrable S.approve S.law := by
  let _ := S.law_probability
  have a (i : Fin S.test.outcomes) : Measurable (fun z => S.outcome z i) := by
    have h : Continuous (fun U : Matrix ο ο ℂ =>
        ∑ j, (U * S.base j * Uᴴ * S.test.measurement i).trace.re) := by
      apply continuous_finsetSum
      intro j _
      have tr : Continuous (Matrix.trace : Matrix ο ο ℂ → ℂ) :=
        (Matrix.traceLinearMap ο ℂ ℂ).continuous_of_finiteDimensional
      have mul : Continuous (fun U : Matrix ο ο ℂ =>
          U * S.base j * Uᴴ * S.test.measurement i) :=
        ((continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose).mul
          continuous_const
      exact Complex.continuous_re.comp (tr.comp mul)
    exact (h.comp_stronglyMeasurable meas).measurable
  have b : Measurable S.approve := by
    simp_rw [show S.approve = _ from funext S.approve_eq]
    exact Finset.measurable_fun_sum _ (fun i _ => (a i).indicator (S.test.measurable i))
  apply (integrable_const (1 : ℝ)).mono' b.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (S.approve_bounds z).1]
  exact (S.approve_bounds z).2

theorem Rotation.approve_high (meas : StronglyMeasurable S.U)
    (Q : Sample e → Fin S.test.outcomes → ℝ) {t : ℝ} (ht : 0 < t)
    (ok : ∀ᵐ z ∂S.law, (∀ i, 0 ≤ Q z i) ∧ (∑ i, Q z i = 1) ∧
      (∀ i, 0 < S.outcome z i → 0 < Q z i) ∧
      predMass (S.missed z) (Q z) ≤ Real.exp (-t))
    (hg : Integrable (fun z => discrepancy (S.outcome z) (Q z)) S.law)
    (avg : (∫ z, discrepancy (S.outcome z) (Q z) ∂S.law) + 1 ≤ t/16) :
    15/16 ≤ ∫ z, S.approve z ∂S.law := by
  let _ := S.law_probability
  apply integrated_tilt ht (S.approve_integrable meas) hg _ avg
  filter_upwards [ok] with z h
  rw [← S.missed_eq]
  exact tilt_tail (S.outcome_nonneg z) h.1 h.2.2.1 (S.outcome_sum z) h.2.1 h.2.2.2

theorem Rotation.loss_piece (z : Sample e) (j : Fin Φ.krausLen) :
    0 ≤ ((1-S.frame j * (S.frame j)ᴴ)*S.part z j).trace.re ∧
    ((1-S.frame j * (S.frame j)ᴴ)*S.part z j).trace.re ≤ S.weight j := by
  let P := S.frame j * (S.frame j)ᴴ
  have pos : 0 ≤ S.part z j := Matrix.nonneg_iff_posSemidef.mpr
    ((S.base_positive j).mul_mul_conjTranspose_same _)
  have pp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (S.frame j)ᴴ,S.iso,Matrix.one_mul]
  have h : Pᴴ = P := by unfold P; rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have hq : 0 ≤ 1-P := by
    have a := Matrix.posSemidef_self_mul_conjTranspose (1-P)
    rw [conjTranspose_sub,conjTranspose_one,h,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,pp,sub_self,sub_zero] at a
    exact Matrix.nonneg_iff_posSemidef.mpr a
  refine ⟨positive_pair hq pos,?_⟩
  have hn : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_self_mul_conjTranspose _)
  have b := pair_mono (sub_le_self (1 : Matrix ο ο ℂ) hn) pos
  rw [Matrix.one_mul] at b
  exact b.trans_eq (S.trace_part z j)

set_option maxHeartbeats 650000 in
theorem Rotation.loss_integrable (meas : StronglyMeasurable S.U) :
    Integrable S.loss S.law := by
  let _ := S.law_probability
  apply integrable_finsetSum
  intro j _
  have a : Continuous (fun U : Matrix ο ο ℂ =>
      ((1-S.frame j * (S.frame j)ᴴ)*(U * S.base j * Uᴴ)).trace.re) := by
    have tr : Continuous (Matrix.trace : Matrix ο ο ℂ → ℂ) :=
      (Matrix.traceLinearMap ο ℂ ℂ).continuous_of_finiteDimensional
    have mul : Continuous (fun U : Matrix ο ο ℂ =>
        (1-S.frame j * (S.frame j)ᴴ)*(U * S.base j * Uᴴ)) :=
      continuous_const.mul ((continuous_id.mul continuous_const).mul
        continuous_id.matrix_conjTranspose)
    exact Complex.continuous_re.comp (tr.comp mul)
  apply (integrable_const (S.weight j)).mono'
    (a.comp_stronglyMeasurable meas).aestronglyMeasurable
  filter_upwards with z
  exact (Real.norm_of_nonneg (S.loss_piece z j).1).trans_le (S.loss_piece z j).2

end LieMemory
