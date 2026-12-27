import OuterComparison.OuterCriterion
import OuterComparison.OuterPrepareDistance

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

/-- A coordinate-free one-row objective. The second term accounts for
the mass returning to the anchor. -/
def outerError (m : OuterModel X Y o P Q) (D : Sq J) (hd : D ∈ outerDomain Q) (i : τ) : ℝ :=
  let A := Q * Y i * Q
  let B := outerMass P X i • D
  have hp := (outer_mass_bounds (m.input i) m.sourceProjection.1 m.sourceProjection.2.1).2.1
  have ha := (outer_mass_bounds (m.target i) m.targetProjection.1 m.targetProjection.2.1).1
  traceDist A B ha.1 (hd.1.smul hp).1 + |A.trace.re - B.trace.re| / 2

theorem outer_error_formula (m : OuterModel X Y o P Q) (hd : D ∈ outerDomain Q) (i : τ) :
    traceDist (outerMix (Y o) (outerMass P X i) D) (Y i)
      (outer_model_state m hd i).1.1 (m.target i).1.1 = outerError m D hd i := by
  have v := m.targetProjection
  have hp := (outer_mass_bounds (m.input i) m.sourceProjection.1 m.sourceProjection.2.1).2.1
  have ha := (outer_mass_bounds (m.target i) v.1 v.2.1).1
  have hs : Q * (Q * Y i * Q) * Q = Q * Y i * Q := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,v.2.1,Matrix.mul_assoc,v.2.1]
  have ht : Q * (outerMass P X i • D) * Q = outerMass P X i • D := by
    rw [Matrix.mul_smul,Matrix.smul_mul,hd.2.2]
  have e := outer_complete_distance v.1 v.2.1 (m.target o) v.2.2.1
    ha hs (hd.1.smul hp) ht (m.target i) (outer_model_state m hd i)
    (m.interior i) (outer_mix_formula _ _ _)
  have a := (m.target i).1.1
  have b := (outer_model_state m hd i).1.1
  refine Eq.trans ?_ e
  exact le_antisymm ((outer_test_iff (outer_model_state m hd i) (m.target i)).mpr
    (fun E he => by
      have f := frame_trace_le a b ((m.target i).2.trans (outer_model_state m hd i).2.symm) he
      rw [← neg_sub, Matrix.neg_mul, trace_neg, Complex.neg_re]
      exact (neg_le_abs _).trans f))
    ((outer_test_iff (m.target i) (outer_model_state m hd i)).mpr (fun E he => by
      have f := frame_trace_le b a ((outer_model_state m hd i).2.trans (m.target i).2.symm) he
      rw [← neg_sub, Matrix.neg_mul, trace_neg, Complex.neg_re]
      exact (neg_le_abs _).trans f))

/-- One measurement followed by preparation can improve every row at once.
The competing returned states are not required to be block diagonal. -/
theorem outer_no_loss (m : OuterModel X Y o P Q)
    (hz : ∀ i, IsQuantumState (Z i)) (h0 : Z o = Y o) (hr : OuterReturn X Z) :
    ∃ D : Sq J, ∃ hd : D ∈ outerDomain Q, ∀ i, outerError m D hd i ≤
      traceDist (Z i) (Y i) (hz i).1.1 (m.target i).1.1 := by
  obtain ⟨H,f,d,K,hk,hs,h⟩ := hr
  have v := m.targetProjection
  have c := outer_comparison m.input hz m.sourceProjection v.1 v.2.1
    (by rw [h0,v.2.2.1]) hk hs h
  obtain ⟨D,hd,g⟩ := outer_factor m hz c
  obtain ⟨T,hT⟩ := outer_refill v.1 v.2.1 (m.target o)
  refine ⟨D,hd,fun i => ?_⟩
  have a : T.apply (Z i) = outerMix (Y o) (outerMass P X i) D := by
    rw [hT _ (hz i),g,outer_mix_formula]
  have b : T.apply (Y i) = Y i := (hT _ (m.target i)).trans (m.interior i).symm
  have k := row_channel_distance T (hz i) (m.target i)
  rw [← outer_error_formula]
  simpa only [a,b] using k

end QuantumCommon
