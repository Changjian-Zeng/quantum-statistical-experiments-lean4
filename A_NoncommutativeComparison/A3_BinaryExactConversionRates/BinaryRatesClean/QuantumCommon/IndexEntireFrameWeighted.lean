import QuantumCommon.IndexEntireFrameProduct
import QuantumCommon.MeanFrameSupportMetric

/-! Equality in the weighted quadratic trace forces Kraus intertwining
after normalization by faithful reference matrices. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : CPTPMap I J) (P : Sq I) (Q : Sq J)

def indexNormalizedKraus (r : Fin T.krausLen) : Matrix J I ℂ := Q * T.kraus r * P

private def normalizeApply (A : Sq I) : Sq J := Q * T.apply (P * A * P) * Q

variable {T P Q} {A : Sq I} {B R : Sq J}

private theorem normalize_sum (T : CPTPMap I J) (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (A : Sq I) : normalizeApply T P Q A =
      ∑ r, indexNormalizedKraus T P Q r * A * (indexNormalizedKraus T P Q r)ᴴ := by
  simp only [normalizeApply, CPTPMap.apply, CPMap.apply, indexNormalizedKraus,
    conjTranspose_mul, hp.eq, hq.eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

private theorem normalize_one (ht : T.apply (P * P) = R * R) (hpq : R * Q = 1)
    (hqp : Q * R = 1) : normalizeApply T P Q 1 = 1 := by
  rw [normalizeApply, Matrix.mul_one, ht, ← Matrix.mul_assoc, hqp, Matrix.one_mul, hpq]

private theorem normalize_trace (T : CPTPMap I J) (hpq : R * Q = 1)
    (hqp : Q * R = 1) (A : Sq I) :
    (R * normalizeApply T P Q A * R).trace = (P * A * P).trace := by
  rw [normalizeApply, Matrix.mul_assoc, Matrix.mul_assoc _ Q R, hqp, Matrix.mul_one,
    ← Matrix.mul_assoc, hpq, Matrix.one_mul, T.apply_trace]

theorem index_normalized_intertwine (hp : P.IsHermitian) (hq : Q.IsHermitian) (hr : R.IsHermitian)
    (hpq : R * Q = 1) (hqp : Q * R = 1) (ht : T.apply (P * P) = R * R)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : T.apply (P * A * P) = R * B * R)
    (hs : (P * (A * A) * P).trace = (R * (B * B) * R).trace) (r : Fin T.krausLen) :
    indexNormalizedKraus T P Q r * A = B * indexNormalizedKraus T P Q r := by
  let L := indexNormalizedKraus T P Q
  let Z := fun k => L k * A - B * L k
  have hA : normalizeApply T P Q A = B := by
    rw [normalizeApply, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hqp,
      Matrix.one_mul, Matrix.mul_assoc, hpq, Matrix.mul_one]
  have hz : ∑ k, Z k * (Z k)ᴴ = normalizeApply T P Q (A * A) -
      B * normalizeApply T P Q A - (normalizeApply T P Q A * B -
      B * normalizeApply T P Q 1 * B) := by
    simp only [Z, L, conjTranspose_sub, conjTranspose_mul, ha.eq, hb.eq, Matrix.sub_mul,
      Matrix.mul_sub, Finset.sum_sub_distrib, normalize_sum T hp hq,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hA, normalize_one ht hpq hqp, Matrix.mul_one, sub_self, sub_zero] at hz
  have hsum : ∑ k, (R * Z k * (R * Z k)ᴴ).trace = 0 := by
    have e : (R * (∑ k, Z k * (Z k)ᴴ) * R).trace = 0 := by
      rw [hz, Matrix.mul_sub, Matrix.sub_mul, trace_sub, normalize_trace T hpq hqp, hs, sub_self]
    simpa only [Matrix.mul_sum, Matrix.sum_mul, trace_sum, conjTranspose_mul, hr.eq,
      Matrix.mul_assoc] using e
  have hn (k : Fin T.krausLen) (_ : k ∈ Finset.univ) : 0 ≤ (R * Z k * (R * Z k)ᴴ).trace :=
    (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  have hzero := trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum r (Finset.mem_univ _))
  have hh := congrArg (fun U : Matrix J I ℂ => Q * U) hzero
  rw [← Matrix.mul_assoc, hqp, Matrix.one_mul, Matrix.mul_zero] at hh
  exact sub_eq_zero.mp hh

theorem index_intertwine_trace (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (hpq : R * Q = 1) (hqp : Q * R = 1) (ht : T.apply (P * P) = R * R)
    (h : ∀ r, indexNormalizedKraus T P Q r * A = B * indexNormalizedKraus T P Q r) :
    (P * A * P).trace = (R * B * R).trace := by
  have he : normalizeApply T P Q A = B * normalizeApply T P Q 1 := by
    simp only [normalize_sum T hp hq, Matrix.mul_sum, Matrix.mul_one, h, Matrix.mul_assoc]
  rw [normalize_one ht hpq hqp, Matrix.mul_one] at he
  rw [← normalize_trace T hpq hqp, he]

end QuantumCommon
