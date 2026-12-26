import QuantumCommon.IndexDegreeSpin
import QuantumCommon.IndexEntireFrameProduct

/-! A physical channel agreeing with a unitary on a noncommuting qubit pair
must agree with that unitary on the whole matrix algebra. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
variable {T : CPTPMap (Fin 2) (Fin 2)} {A B U : Sq (Fin 2)}

private theorem indexDegree_square_unit {c : ℂ} (hc : c ≠ 0)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : A * A = c • (1 : Sq (Fin 2))) (ht : B * B = c • (1 : Sq (Fin 2)))
    (he : T.apply A = B) : T.apply 1 = 1 := by
  let Z := fun k => T.kraus k * A - B * T.kraus k
  have hz : ∑ k, Z k * (Z k)ᴴ =
      T.apply (A * A) - B * T.apply A - (T.apply A * B - B * T.apply 1 * B) := by
    simp only [Z, conjTranspose_sub, conjTranspose_mul, ha.eq, hb.eq, Matrix.sub_mul,
      Matrix.mul_sub, Finset.sum_sub_distrib, CPTPMap.apply, CPMap.apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hsum : ∑ k, (Z k * (Z k)ᴴ).trace = 0 := by
    have hlast : (B * T.apply 1 * B).trace = (B * B).trace := by
      rw [trace_mul_cycle,ht,Matrix.smul_mul,Matrix.one_mul,trace_smul,trace_smul,
        T.apply_trace]
    rw [← trace_sum,hz,he,trace_sub,trace_sub,trace_sub,hlast,T.apply_trace,hs,ht,
      sub_self]
  have hn (k : Fin T.krausLen) (_ : k ∈ Finset.univ) : 0 ≤ (Z k * (Z k)ᴴ).trace :=
    (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  have hk (r : Fin T.krausLen) : T.kraus r * A = B * T.kraus r := by
    exact sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum r (Finset.mem_univ _)))
  have hf : T.apply A = B * T.apply 1 := by
    simp only [CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.mul_one, hk, Matrix.mul_assoc]
  rw [he] at hf
  have hh := congrArg (fun M => B * M) hf
  simp only [← Matrix.mul_assoc, ht, Matrix.smul_mul, Matrix.one_mul] at hh
  exact smul_right_injective _ hc hh.symm

/-- Equal-trace Hermitian qubit inputs with a nonzero difference fix the unital
normalization when their images have the same unitary change of basis. -/
theorem indexDegree_qubit_unital (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : A.trace = B.trace) (hne : A ≠ B) (hu : Uᴴ * U = 1)
    (ht : T.apply A = U * A * Uᴴ) (hs : T.apply B = U * B * Uᴴ) : T.apply 1 = 1 := by
  have hz : (A - B).trace = 0 := by rw [trace_sub,he,sub_self]
  obtain ⟨c,hc,hc'⟩ := indexDegree_traceless_square hz (ha.sub hb) (sub_ne_zero.mpr hne)
  have hd : T.apply (A-B) = U * (A-B) * Uᴴ := by
    rw [T.apply_sub,ht,hs,Matrix.mul_sub,Matrix.sub_mul]
  refine indexDegree_square_unit (Complex.ofReal_ne_zero.mpr hc.ne') (ha.sub hb) ?_ hc' ?_ hd
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (ha.sub hb).eq,Matrix.mul_assoc]
  · have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
    simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
    rw [Matrix.mul_assoc U, hc',Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hv]

private theorem indexDegree_kraus_comm (hu : Uᴴ * U = 1) (ha : A.IsHermitian)
    (ht : T.apply A = U * A * Uᴴ) (hT : T.apply 1 = 1) (r : Fin T.krausLen) :
    Commute A (Uᴴ * T.kraus r) := by
  have he : (U * A * Uᴴ).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ha.eq,Matrix.mul_assoc]
  have hs : (A * A).trace = (U * A * Uᴴ * (U * A * Uᴴ)).trace := by
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
    rw [trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hk := index_unit_intertwine hT ha he ht hs r
  show A * (Uᴴ * T.kraus r) = Uᴴ * T.kraus r * A
  rw [Matrix.mul_assoc Uᴴ (T.kraus r) A, hk]
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- Noncommutation forces uniqueness of the entire channel action, including
on matrices outside the span of the two given rows. -/
theorem indexDegree_channel_unique (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : A.trace = B.trace) (hne : ¬ Commute A B) (hu : Uᴴ * U = 1)
    (ht : T.apply A = U * A * Uᴴ) (hs : T.apply B = U * B * Uᴴ)
    (M : Sq (Fin 2)) : T.apply M = U * M * Uᴴ := by
  have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have hT := indexDegree_qubit_unital ha hb he (fun e => hne (by rw [e])) hu ht hs
  have hk (r : Fin T.krausLen) : T.kraus r * M = U * M * Uᴴ * T.kraus r := by
    obtain ⟨c,hc⟩ := indexDegree_qubit_scalar hne (indexDegree_kraus_comm hu ha ht hT r)
      (indexDegree_kraus_comm hu hb hs hT r)
    have hr : T.kraus r = c • U := by
      rw [← Matrix.one_mul (T.kraus r), ← hv, Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_assoc (U * M) Uᴴ, hc, Matrix.mul_smul, Matrix.mul_one,
      hr, Matrix.smul_mul]
  have h : T.apply M = U * M * Uᴴ * T.apply 1 := by
    simp only [CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.mul_one,hk,Matrix.mul_assoc]
  rwa [hT, Matrix.mul_one] at h

end QuantumCommon
