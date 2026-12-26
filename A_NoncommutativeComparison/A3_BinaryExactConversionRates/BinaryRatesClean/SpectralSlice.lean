import SimplePacket

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix QuantumCommon BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

theorem spectral_slice {L : Type} {X : Packet L} (h : ¬ Simple X) :
    ∃ P : Sq X.D, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Links X X P := by
  unfold Simple at h
  push Not at h
  obtain ⟨H,hh,comm,ns⟩ := h
  have ix : Nonempty X.D := by
    by_contra! he
    apply ns 0
    ext i
    exact isEmptyElim i
  obtain ⟨k⟩ := ix
  let a := hh.eigenvalues k
  let T : Sq X.D := a • (1 : Sq X.D) - H
  have ht : T.IsHermitian := by
    unfold T
    exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint a from rfl)).sub hh
  have nz : T ≠ 0 := by
    intro e
    apply ns (a : ℂ)
    rw [Complex.coe_smul]
    exact (sub_eq_zero.mp e).symm
  have nu : ¬ IsUnit T := by
    have v := spectrum.mem_iff.mp (hh.eigenvalues_mem_spectrum_real k)
    rw [Algebra.algebraMap_eq_smul_one] at v
    exact v
  refine ⟨binFlagProj T, (binFlagProj_effect T).1.1, arcOrbitProj_idem _, ?_, ?_, ?_⟩
  · intro e
    have b := binFlagProj_fix T
    rw [e, Matrix.zero_mul] at b
    exact nz b.symm
  · intro e
    obtain ⟨R,hr⟩ := binFlagProj_factor T
    exact nu (isUnit_of_mul_isUnit_left (show IsUnit (T * R) by rw [← hr, e]; exact isUnit_one))
  · intro i
    apply WordFixed.support_pull ht ht (show (0:ℝ) < 1 from one_pos)
    rw [Complex.ofReal_one, one_smul]
    unfold T
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, comm]

end TraceStates

#print axioms TraceStates.spectral_slice
