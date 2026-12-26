import Base
import QuantumCommon.Core

/-! The obstruction to Kraus intertwining for projections is a sum of
squares. Its trace against the source experiment can be read from the
change in the second moment of the entire family. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def meanDualApply (T : CPTPMap I J) (Y : Sq J) : Sq I :=
  ∑ r, (T.kraus r)ᴴ * Y * T.kraus r

theorem mean_dual_pairing (T : CPTPMap I J) (Y : Sq J) (X : Sq I) :
    (meanDualApply T Y * X).trace = (Y * T.apply X).trace := by
  simp only [meanDualApply,CPTPMap.apply,CPMap.apply,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem mean_kraus_cover (T : CPTPMap I J) {P : Sq I} {Q : Sq J}
    (hp : P.IsHermitian) (ep : P * P = P) (eq : Q * Q = Q) (hT : T.apply P = Q) :
    ∀ r, Q * T.kraus r * P = T.kraus r * P := by
  let U := 1-Q
  let R := fun r => U * T.kraus r * P
  have z : ∑ r, R r * (R r)ᴴ = 0 := by
    calc
      _ = U * T.apply P * Uᴴ := by
        simp only [R,CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul,
          conjTranspose_mul,hp.eq,Matrix.mul_assoc]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Matrix.mul_assoc P P,ep]
      _ = 0 := by rw [hT,show U * Q = 0 by
                    rw [show U = 1-Q from rfl,Matrix.sub_mul,Matrix.one_mul,eq,sub_self],
                   Matrix.zero_mul]
  have hn : ∀ r ∈ Finset.univ, 0 ≤ R r * (R r)ᴴ :=
    fun r _ => (posSemidef_self_mul_conjTranspose _).nonneg
  intro r
  have h := Matrix.self_mul_conjTranspose_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp z r (Finset.mem_univ _))
  dsimp [R,U] at h
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem mean_kraus_defect (T : CPTPMap I J) {P : Sq I} {Q : Sq J}
    (hp : P.IsHermitian) (ep : P * P = P)
    (hq : Q.IsHermitian) (eq : Q * Q = Q) (hT : T.apply P = Q) :
    let R := fun r => Q * T.kraus r - T.kraus r * P
    ∑ r, (R r)ᴴ * R r = meanDualApply T Q - P := by
  intro R
  have hf := mean_kraus_cover T hp ep eq hT
  have g (r) : P * (T.kraus r)ᴴ * Q = P * (T.kraus r)ᴴ := by
    have w := congrArg Matrix.conjTranspose (hf r)
    rwa [conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,hq.eq,hp.eq,
      ← Matrix.mul_assoc] at w
  calc
    _ = ∑ r, ((T.kraus r)ᴴ * Q * T.kraus r - (T.kraus r)ᴴ * T.kraus r * P -
        (P * ((T.kraus r)ᴴ * T.kraus r) - P * ((T.kraus r)ᴴ * T.kraus r) * P)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have u : ((T.kraus r)ᴴ * Q) * (Q * T.kraus r) =
          (T.kraus r)ᴴ * Q * T.kraus r := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Q Q,eq]
      have v : ((T.kraus r)ᴴ * Q) * (T.kraus r * P) =
          (T.kraus r)ᴴ * T.kraus r * P := by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,hf,Matrix.mul_assoc]
      have w : P * (T.kraus r)ᴴ * (Q * T.kraus r) =
          P * ((T.kraus r)ᴴ * T.kraus r) := by
        rw [← Matrix.mul_assoc,g,Matrix.mul_assoc]
      have x : P * (T.kraus r)ᴴ * (T.kraus r * P) =
          P * ((T.kraus r)ᴴ * T.kraus r) * P := by simp only [Matrix.mul_assoc]
      dsimp [R]
      rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hq.eq,hp.eq,
        Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,u,v,w,x]
    _ = _ := by
      simp only [Finset.sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
        T.trace_preserving,Matrix.one_mul,Matrix.mul_one,ep,sub_self,sub_zero,meanDualApply]

theorem mean_kraus_defect_psd (T : CPTPMap I J) {P : Sq I} {Q : Sq J}
    (hp : P.IsHermitian) (ep : P * P = P)
    (hq : Q.IsHermitian) (eq : Q * Q = Q) (hT : T.apply P = Q) :
    (meanDualApply T Q - P).PosSemidef := by
  rw [← mean_kraus_defect T hp ep hq eq hT]
  exact posSemidef_sum _ fun r _ => posSemidef_conjTranspose_mul_self _

variable {ι : Type} [Fintype ι]

theorem mean_dual_intertwine (T : CPTPMap I J) (P : ι → Sq I) (Q : ι → Sq J)
    (hp : ∀ i, (P i).IsHermitian) (ep : ∀ i, P i * P i = P i)
    (hq : ∀ i, (Q i).IsHermitian) (eq : ∀ i, Q i * Q i = Q i)
    (hT : ∀ i, T.apply (P i) = Q i) (hs : (∑ i, P i).PosDef)
    (h : ∀ i j, (P i * P j).trace = (Q i * Q j).trace) :
    ∀ i r, Q i * T.kraus r = T.kraus r * P i := by
  intro i r
  let R := fun s => Q i * T.kraus s - T.kraus s * P i
  have hd := mean_kraus_defect_psd T (hp i) (ep i) (hq i) (eq i) (hT i)
  have z (j) : P j * (meanDualApply T (Q i) - P i) * P j = 0 := by
    have hu := hd.mul_mul_conjTranspose_same (P j)
    rw [(hp j).eq] at hu
    apply hu.trace_eq_zero_iff.mp
    rw [trace_mul_comm,← Matrix.mul_assoc,ep,trace_mul_comm,Matrix.sub_mul,trace_sub,
      mean_dual_pairing,hT,h,sub_self]
  have hz (j) : R r * P j = 0 := by
    have e : ∑ s, (R s * P j)ᴴ * (R s * P j) = 0 := by
      calc
        _ = P j * (∑ s, (R s)ᴴ * R s) * P j := by
          simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,(hp j).eq,
            Matrix.mul_assoc]
        _ = 0 := by
          have g : ∑ s, (R s)ᴴ * R s = meanDualApply T (Q i) - P i :=
            mean_kraus_defect T (hp i) (ep i) (hq i) (eq i) (hT i)
          rw [g,z]
    have hn : ∀ s ∈ Finset.univ, 0 ≤ (R s * P j)ᴴ * (R s * P j) :=
      fun s _ => (posSemidef_conjTranspose_mul_self _).nonneg
    exact Matrix.conjTranspose_mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp e r (Finset.mem_univ _))
  have hsum : R r * (∑ j, P j) = 0 := by
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => hz j
  have hinv := Matrix.mul_nonsing_inv _ ((∑ j, P j).isUnit_iff_isUnit_det.mp hs.isUnit)
  apply sub_eq_zero.mp
  change R r = 0
  rw [← Matrix.mul_one (R r),← hinv,← Matrix.mul_assoc,hsum,Matrix.zero_mul]

theorem mean_dual_projection (T : CPTPMap I J) (P : ι → Sq I) (Q : ι → Sq J)
    (hp : ∀ i, (P i).IsHermitian) (ep : ∀ i, P i * P i = P i)
    (hq : ∀ i, (Q i).IsHermitian) (eq : ∀ i, Q i * Q i = Q i)
    (hT : ∀ i, T.apply (P i) = Q i) (hs : (∑ i, P i).PosDef)
    (h : ∀ i j, (P i * P j).trace = (Q i * Q j).trace) :
    ∀ i, meanDualApply T (Q i) = P i := by
  intro i
  have hf := mean_dual_intertwine T P Q hp ep hq eq hT hs h
  unfold meanDualApply
  simp only [Matrix.mul_assoc,hf]
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul,T.trace_preserving,Matrix.one_mul]

end QuantumCommon
