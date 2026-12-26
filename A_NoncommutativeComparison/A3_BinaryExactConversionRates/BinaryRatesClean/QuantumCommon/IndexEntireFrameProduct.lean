import QuantumCommon.Core
import Base

/-! Preservation of the quadratic trace forces multiplication on the left
for a common unital quantum channel. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {T : CPTPMap I J} {A : Sq I} {B : Sq J}

/-- With equality of second moments, each Kraus operator intertwines the two observables. -/
theorem index_unit_intertwine (ht : T.apply 1 = 1) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : T.apply A = B) (hs : (A * A).trace = (B * B).trace) (r : Fin T.krausLen) :
    T.kraus r * A = B * T.kraus r := by
  let Z := fun k => T.kraus k * A - B * T.kraus k
  have hz : ∑ k, Z k * (Z k)ᴴ =
      T.apply (A * A) - B * T.apply A - (T.apply A * B - B * T.apply 1 * B) := by
    simp only [Z, conjTranspose_sub, conjTranspose_mul, ha.eq, hb.eq, Matrix.sub_mul,
      Matrix.mul_sub, Finset.sum_sub_distrib, CPTPMap.apply, CPMap.apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hsum : ∑ k, (Z k * (Z k)ᴴ).trace = 0 := by
    rw [← trace_sum, hz, he, ht, Matrix.mul_one, sub_self, sub_zero, trace_sub,
      T.apply_trace, hs, sub_self]
  have hn (k : Fin T.krausLen) (_ : k ∈ Finset.univ) : 0 ≤ (Z k * (Z k)ᴴ).trace :=
    (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  exact sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum r (Finset.mem_univ _)))

theorem index_unit_mul (ht : T.apply 1 = 1) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : T.apply A = B) (hs : (A * A).trace = (B * B).trace) (P : Sq I) :
    T.apply (A * P) = B * T.apply P := by
  simp only [CPTPMap.apply, CPMap.apply, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc, index_unit_intertwine ht ha hb he hs k]
  simp only [Matrix.mul_assoc]

/-- An exact unital channel realizing transposition must preserve the order of
the three factors in the trace as well as reverse it. -/
theorem index_unit_reverse_trace {T : CPTPMap I I} (ht : T.apply 1 = 1) {B C : Sq I}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (e : T.apply A = Aᵀ) (f : T.apply B = Bᵀ) (g : T.apply C = Cᵀ) :
    (A * B * C).trace = (C * B * A).trace := by
  have hs (P : Sq I) : (P * P).trace = (Pᵀ * Pᵀ).trace := by
    rw [← transpose_mul, trace_transpose]
  rw [← T.apply_trace, Matrix.mul_assoc, index_unit_mul ht ha ha.transpose e (hs A),
    index_unit_mul ht hb hb.transpose f (hs B), g, ← transpose_mul, ← transpose_mul,
    trace_transpose]

end QuantumCommon
