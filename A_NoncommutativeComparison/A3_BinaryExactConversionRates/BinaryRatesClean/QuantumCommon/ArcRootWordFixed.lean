import QuantumCommon.ArcRootWordRecovery

/-! Equality in the two weighted Schwarz inequalities forces simultaneous
Kraus intertwining, including for non-Hermitian letters. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {T : CPTPMap I J} {U : CPTPMap J I}
    {R A : Sq I} {S B : Sq J}

def ArcRootFixed (T : CPTPMap I J) (U : CPTPMap J I) (A : Sq I) (B : Sq J) : Prop :=
  meanDualApply T B = A ∧ meanDualApply U A = B

theorem arcRoot_dual_star (T : CPTPMap I J) (B : Sq J) :
    meanDualApply T Bᴴ = (meanDualApply T B)ᴴ := by
  simp only [meanDualApply,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem ArcRootFixed.star (h : ArcRootFixed T U A B) : ArcRootFixed T U Aᴴ Bᴴ :=
  ⟨by rw [arcRoot_dual_star,h.1],by rw [arcRoot_dual_star,h.2]⟩

theorem ArcRootFixed.symm (h : ArcRootFixed T U A B) : ArcRootFixed U T B A := ⟨h.2,h.1⟩

theorem arcRoot_dual_of_intertwine (h : ∀ r, B * T.kraus r = T.kraus r * A) :
    meanDualApply T B = A := by
  simp only [meanDualApply,Matrix.mul_assoc,h]
  rw [show (∑ r, (T.kraus r)ᴴ * (T.kraus r * A)) =
      (∑ r, (T.kraus r)ᴴ * T.kraus r) * A from by simp only [Matrix.sum_mul,Matrix.mul_assoc],
    T.trace_preserving,Matrix.one_mul]

private theorem arcRoot_dual_squares (hr : R.PosDef) (ht : T.apply R = S)
    (e : meanDualApply T B = A) :
    (Aᴴ * A * R).trace ≤ (Bᴴ * B * S).trace ∧
    ((Aᴴ * A * R).trace = (Bᴴ * B * S).trace →
      ∀ r, B * T.kraus r = T.kraus r * A) := by
  let Z r := B * T.kraus r - T.kraus r * A
  have em : ∑ r, (Z r)ᴴ * Z r = meanDualApply T (Bᴴ * B) - Aᴴ * A := by
    have ee := (arcRoot_dual_star T B).trans (congrArg Matrix.conjTranspose e)
    calc
      _ = meanDualApply T (Bᴴ * B) - Aᴴ * meanDualApply T B -
          (meanDualApply T Bᴴ * A - Aᴴ * (∑ r, (T.kraus r)ᴴ * T.kraus r) * A) := by
        simp only [Z,conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
          Finset.sum_sub_distrib,meanDualApply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = _ := by rw [e,ee,T.trace_preserving,Matrix.mul_one,sub_self,sub_zero]
  have et : ∑ r, ((Z r)ᴴ * Z r * R).trace = (Bᴴ * B * S).trace - (Aᴴ * A * R).trace := by
    rw [← trace_sum,← Matrix.sum_mul,em,Matrix.sub_mul,trace_sub,mean_dual_pairing,ht]
  have hn (r : Fin T.krausLen) (_ : r ∈ Finset.univ) : 0 ≤ ((Z r)ᴴ * Z r * R).trace :=
    (positive_trace_product (posSemidef_conjTranspose_mul_self _) hr.posSemidef).1
  refine ⟨sub_nonneg.mp (et ▸ Finset.sum_nonneg hn),?_⟩
  intro he r
  rw [he,sub_self] at et
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp et r (Finset.mem_univ _)
  have h := (positive_trace_product (posSemidef_conjTranspose_mul_self (Z r))
    hr.posSemidef).2.mp hz
  have e₀ : (Z r)ᴴ * Z r = 0 := hr.isUnit.mul_right_cancel (h.trans (Matrix.zero_mul R).symm)
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp e₀)

theorem ArcRootFixed.intertwine (h : ArcRootFixed T U A B)
    (hr : R.PosDef) (hs : S.PosDef) (ht : T.apply R = S) (hu : U.apply S = R) :
    ∀ r, B * T.kraus r = T.kraus r * A := by
  have e := arcRoot_dual_squares hr ht h.1
  exact e.2 (le_antisymm e.1 (arcRoot_dual_squares hs hu h.2).1)

end QuantumCommon
