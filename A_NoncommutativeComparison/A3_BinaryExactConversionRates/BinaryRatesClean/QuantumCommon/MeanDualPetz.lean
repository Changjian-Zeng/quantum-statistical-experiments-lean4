import QuantumCommon.MeanDualProjection
import QuantumCommon.MeanMetric
import QuantumCommon.MeanFramePower

/-! Explicit normalized adjoint of a physical channel for the symmetric
quadratic form. No commutativity or trace normalization of the reference
matrices is required. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {R : Sq I} {S : Sq J}

theorem mean_sqrt_products (hr : R.PosDef) :
    mpow R (1/2) * mpow R (1/2) = R ∧
    mpow R (1/2) * mpow R (-1/2) = 1 ∧
    mpow R (-1/2) * mpow R (1/2) = 1 ∧
    mpow R (-1/2) * R * mpow R (-1/2) = 1 := by
  have e : mpow R (1/2) * mpow R (1/2) = R := by
    rw [← mpow_add hr,show (1/2:ℝ)+1/2=1 by norm_num,mpow_one hr]
  have f : mpow R (1/2) * mpow R (-1/2) = 1 := by
    rw [← mpow_add hr,show (1/2:ℝ)+ -1/2=0 by norm_num,frame_mpow_zero hr]
  have g : mpow R (-1/2) * mpow R (1/2) = 1 := by
    rw [← mpow_add hr,show (-1/2:ℝ)+1/2=0 by norm_num,frame_mpow_zero hr]
  refine ⟨e,f,g,?_⟩
  calc
    _ = mpow R (-1/2) * (mpow R (1/2) * mpow R (1/2)) * mpow R (-1/2) := by rw [e]
    _ = _ := by rw [← Matrix.mul_assoc,g,Matrix.one_mul,f]

def meanPetzK (T : CPTPMap I J) (R : Sq I) (S : Sq J) (r : Fin T.krausLen) : Matrix I J ℂ :=
  mpow R (1/2) * (T.kraus r)ᴴ * mpow S (-1/2)

theorem mean_petz_tp (T : CPTPMap I J) (hr : R.PosDef) (hs : S.PosDef) (h : T.apply R = S) :
    ∑ r, (meanPetzK T R S r)ᴴ * meanPetzK T R S r = 1 := by
  obtain ⟨hr₁,_,_,_⟩ := mean_sqrt_products hr
  obtain ⟨_,_,_,hs₁⟩ := mean_sqrt_products hs
  calc
    _ = mpow S (-1/2) * T.apply R * mpow S (-1/2) := by
      simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul,
        meanPetzK,conjTranspose_mul,conjTranspose_conjTranspose,(mpow_posDef hr (1/2)).1.eq,
        (mpow_posDef hs (-1/2)).1.eq,Matrix.mul_assoc]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Matrix.mul_assoc (mpow R (1/2)) (mpow R (1/2)),hr₁]
    _ = _ := by rw [h,hs₁]

def meanPetzMap (T : CPTPMap I J) (hr : R.PosDef) (hs : S.PosDef) (h : T.apply R = S) :
    CPTPMap J I where
  krausLen := T.krausLen
  kraus := meanPetzK T R S
  trace_preserving := mean_petz_tp T hr hs h

theorem mean_petz_action (T : CPTPMap I J) (hr : R.PosDef) (hs : S.PosDef) (h : T.apply R = S)
    (Y : Sq J) : (meanPetzMap T hr hs h).apply Y =
      mpow R (1/2) * meanDualApply T (mpow S (-1/2) * Y * mpow S (-1/2)) * mpow R (1/2) := by
  change ∑ r, meanPetzK T R S r * Y * (meanPetzK T R S r)ᴴ = _
  simp only [meanDualApply,Matrix.mul_sum,Matrix.sum_mul,meanPetzK,conjTranspose_mul,
    conjTranspose_conjTranspose,(mpow_posDef hr (1/2)).1.eq,(mpow_posDef hs (-1/2)).1.eq,
    Matrix.mul_assoc]

theorem mean_petz_adjoint (T : CPTPMap I J) (hr : R.PosDef) (hs : S.PosDef) (h : T.apply R = S) :
    meanAdjoint T R S (meanPetzMap T hr hs h) := by
  obtain ⟨e,f,g,_⟩ := mean_sqrt_products hr
  refine ⟨h,?_,?_⟩
  · have u : meanDualApply T 1 = 1 := by
      simp only [meanDualApply,Matrix.mul_one,T.trace_preserving]
    rw [mean_petz_action,(mean_sqrt_products hs).2.2.2,u,Matrix.mul_one,e]
  · intro X Y
    let Z := meanDualApply T (mpow S (-1/2) * Y * mpow S (-1/2))
    have w : (mpow S (-1/2) * T.apply X * mpow S (-1/2) * Y).trace = (X * Z).trace := by
      rw [trace_mul_comm X Z]
      unfold Z
      rw [mean_dual_pairing,trace_mul_comm _ (T.apply X)]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm (mpow S (-1/2))]
      simp only [Matrix.mul_assoc]
    rw [meanPair,meanPair,mean_petz_action,w]
    change (X * Z).trace.re =
      (mpow R (-1/2) * X * mpow R (-1/2) * (mpow R (1/2) * Z * mpow R (1/2))).trace.re
    rw [← Matrix.mul_assoc _ _ (mpow R (1/2)),trace_mul_comm _ (mpow R (1/2))]
    simp only [← Matrix.mul_assoc,f,Matrix.one_mul]
    rw [Matrix.mul_assoc X,g,Matrix.mul_one]

theorem mean_petz_exists (T : CPTPMap I J) (hr : R.PosDef) (hs : S.PosDef) (h : T.apply R = S) :
    ∃ U : CPTPMap J I, meanAdjoint T R S U :=
  ⟨meanPetzMap T hr hs h,mean_petz_adjoint T hr hs h⟩

end QuantumCommon
