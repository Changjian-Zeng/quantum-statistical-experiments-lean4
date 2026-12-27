import QuantumCommon.OrderDomain

/-! Pure anchors have an explicit complementary projection. A commuting
target is determined by its complementary compression and trace. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J] {R W : Sq J}

theorem outer_pure_projection (hr : IsQuantumState R) (hr' : R * R = R) :
    (1-R).IsHermitian ∧ (1-R)*(1-R)=1-R ∧ (1-R)*R*(1-R)=0 ∧
      supportedIn (1-(1-R)) R := by
  refine ⟨?_,?_,?_,?_⟩
  · exact isHermitian_one.sub hr.1.1
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hr',sub_self,sub_zero]
  · rw [Matrix.sub_mul,Matrix.one_mul,hr',sub_self,Matrix.zero_mul]
  · rw [sub_sub_cancel]
    exact domain_of_le (by rw [sub_self];exact PosSemidef.zero)

theorem outer_pure_exists (hr : IsQuantumState R) (hr' : R * R = R) :
    ∃ P : Sq J, P.IsHermitian ∧ P * P = P ∧ P * R * P = 0 ∧ supportedIn (1-P) R :=
  ⟨1-R,outer_pure_projection hr hr'⟩

theorem outer_pure_block (hr : IsQuantumState R) (hr' : R * R = R)
    (hw : W.PosSemidef) : R * W * R = (R * W * R).trace.re • R := by
  have h := hw.mul_mul_conjTranspose_same R
  rw [hr.1.1.eq] at h
  have p := loewnerLE_conjTranspose_mul_mul (psd_le_trace_re_smul_one h) R
  have e : R * (R * W * R) * R = R * W * R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr', Matrix.mul_assoc (R * W), hr']
  rw [hr.1.1.eq,e,Matrix.mul_smul,Matrix.mul_one, Matrix.smul_mul,hr',Complex.coe_smul] at p
  exact (short_eq_of_order p (by rw [trace_smul,hr.2,Complex.real_smul,mul_one,Complex.ofReal_re])).symm

theorem outer_pure_target (hr : IsQuantumState R) (hr' : R * R = R)
    (hw : IsQuantumState W) (hc : Commute R W) :
    W = (1 - ((1-R)*W*(1-R)).trace.re) • R + (1-R)*W*(1-R) := by
  have k : R * W * R = R * W := by
    rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,hr']
  have t : (1-R)*W*(1-R) = W - R * W := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_sub, Matrix.mul_one, k, sub_self, sub_zero, hc.eq]
  have block := outer_pure_block hr hr' hw.1
  rw [k] at block
  rw [t,trace_sub,hw.2,Complex.sub_re,Complex.one_re,sub_sub_cancel,← block,add_sub_cancel]

end QuantumCommon
