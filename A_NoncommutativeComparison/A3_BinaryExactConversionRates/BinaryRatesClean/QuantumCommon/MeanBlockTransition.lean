import QuantumCommon.MeanDualProjection
import QuantumCommon.MeanBlockMoment
import QuantumCommon.SignedTest

/-! Transition probabilities increase under exact conversion of
projection families and are preserved by two-way conversion. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B : Sq I} {C : Sq J} {P : τ → Sq I} {Q : τ → Sq J}

theorem projection_transition_le (T : CPTPMap I J) (ha : A.PosSemidef) (hc : C.PosSemidef)
    (ha2 : A*A=A) (hc2 : C*C=C) (h : T.apply A = C) (hb : B.PosSemidef) :
    (A*B).trace ≤ (C*T.apply B).trace := by
  have g := (positive_trace_product (mean_kraus_defect_psd T ha.1 ha2 hc.1 hc2 h) hb).1
  rwa [Matrix.sub_mul,trace_sub,mean_dual_pairing,sub_nonneg] at g

theorem projection_transition_exact_le (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (hp2 : ∀ i, P i*P i=P i) (hq2 : ∀ i, Q i*Q i=Q i)
    (hxy : Exact P Q) (i j : τ) : (P i*P j).trace ≤ (Q i*Q j).trace := by
  obtain ⟨T,hT⟩ := hxy
  simpa only [hT] using projection_transition_le T (hp i) (hq i) (hp2 i) (hq2 i) (hT i) (hp j)

theorem projection_transition_eq (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (hp2 : ∀ i, P i*P i=P i) (hq2 : ∀ i, Q i*Q i=Q i)
    (hxy : Exact P Q) (hyx : Exact Q P) (i j : τ) :
    (P i*P j).trace = (Q i*Q j).trace :=
  le_antisymm (projection_transition_exact_le hp hq hp2 hq2 hxy i j)
    (projection_transition_exact_le hq hp hq2 hp2 hyx i j)

theorem projection_transition_moment [Fintype τ]
    (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (hp2 : ∀ i, P i*P i=P i) (hq2 : ∀ i, Q i*Q i=Q i) (hxy : Exact P Q) :
    ((∑ i, P i)^2).trace = ((∑ i, Q i)^2).trace ↔
    ∀ i j, (P i * P j).trace = (Q i * Q j).trace :=
  projection_moment_iff (projection_transition_exact_le hp hq hp2 hq2 hxy)

end QuantumCommon