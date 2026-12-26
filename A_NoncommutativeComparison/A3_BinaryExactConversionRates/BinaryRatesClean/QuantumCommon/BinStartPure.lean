import QuantumCommon.BinStart

/-! Pure output rigidity for finite ensembles. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Finset
open scoped ComplexOrder
set_option maxHeartbeats 900000
variable {G T : Type} [Fintype G] [DecidableEq G] [Fintype T]

omit [DecidableEq G] in
theorem binStart_pure_fixed {u : G → ℂ} {R : Sq G}
    (hR : IsQuantumState R) (he : vecProj u * R = R) : R = vecProj u := by
  have hh : R * vecProj u = R := by
    simpa only [conjTranspose_mul,(vecProj_isHermitian u).eq,hR.1.1.eq]
      using congrArg Matrix.conjTranspose he
  have hc : (vecProj u * R).trace = 1 := by rw [he,hR.2]
  calc
    R = vecProj u * R * vecProj u := by rw [he,hh]
    _ = vecProj u := by
      unfold vecProj at hc ⊢
      rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm] at hc
      rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, hc, one_smul]

/-- Every positive-mass component of an ensemble with a pure average is
    itself that pure state. No assumption on zero-mass components is needed. -/
theorem binStart_pure_ensemble {u : G → ℂ} (hu : star u ⬝ᵥ u = 1)
    {a : T → ℂ} (ha : ∀ t, 0 ≤ a t) {R : T → Sq G} (hR : ∀ t, IsQuantumState (R t))
    (hs : ∑ t, a t • R t = vecProj u) {i : T} (hi : a i ≠ 0) :
    R i = vecProj u := by
  let P := vecProj u
  have hp : IsQuantumState P :=
    ⟨vecProj_posSemidef _, by rw [show P = vecProj u from rfl,vecProj,trace_vecMulVec,
      dotProduct_comm,hu]⟩
  have hd : (1 - P).PosSemidef := (state_effect hp).2
  have hid : P * P = P := by
    unfold P vecProj
    rw [vecMulVec_mul_vecMulVec,hu,one_smul]
  have hv : ∑ t, a t * ((1-P) * R t).trace = 0 := by
    have h : ((1 - P) * ∑ t, a t • R t).trace = 0 := by
      rw [hs, Matrix.sub_mul, Matrix.one_mul, hid, sub_self, trace_zero]
    simpa only [Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul] using h
  have hx := (sum_eq_zero_iff_of_nonneg (fun t _ =>
    mul_nonneg (ha t) (positive_trace_product hd (hR t).1).1)).mp hv i (mem_univ i)
  have hz := (positive_trace_product hd (hR i).1).2.mp ((mul_eq_zero.mp hx).resolve_left hi)
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
  exact binStart_pure_fixed (hR i) hz.symm

end QuantumCommon
