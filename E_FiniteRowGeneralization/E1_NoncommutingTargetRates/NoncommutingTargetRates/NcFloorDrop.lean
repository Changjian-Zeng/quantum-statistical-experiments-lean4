import NcFloorSupport

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {C E A T : Sq D} {p d : ℝ}

theorem floor_symm (E : Sq D) :
    let S := (1/2:ℝ) • (E + Eᴴ)
    S.IsHermitian ∧ ‖S‖ ≤ ‖E‖ := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_add,
      conjTranspose_conjTranspose,add_comm]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [norm_add_le E Eᴴ,l2_opNorm_conjTranspose E]

omit [DecidableEq D] in
theorem floor_symm_image (C E : Sq D) (h : (C*E*Cᴴ).IsHermitian) :
    C*((1/2:ℝ) • (E+Eᴴ))*Cᴴ = C*E*Cᴴ := by
  have he := h.eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc] at he
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,he,
    ← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]

theorem floor_error_le (C E : Sq D) (h : (C*E*Cᴴ).IsHermitian) (hn : ‖E‖ ≤ p) :
    C*E*Cᴴ ≤ p • (C*Cᴴ) := by
  let S := (1/2:ℝ) • (E + Eᴴ)
  obtain ⟨hs,hu⟩ := floor_symm E
  have hh := IsSelfAdjoint.le_algebraMap_norm_self S hs
  rw [Algebra.algebraMap_eq_smul_one] at hh
  have ht := floor_sandwich_le (hh.trans
    (smul_le_smul_of_nonneg_right (hu.trans hn) zero_le_one)) C
  conv_rhs at ht => rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [← floor_symm_image C E h]
  exact ht

theorem floor_matrix_drop (ha : C*Cᴴ = A) (he : T = d • A - C*E*Cᴴ)
    (ht : T.IsHermitian) (hn : ‖E‖ ≤ d-p) : p • A ≤ T := by
  have hh : (C*E*Cᴴ).IsHermitian := by
    have he' : C*E*Cᴴ = d • A - T := by rw [he,sub_sub_cancel]
    rw [he',← ha]
    apply Matrix.IsHermitian.sub _ ht
    rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,
      (posSemidef_self_mul_conjTranspose C).1.eq]
  have hl := floor_error_le C E hh hn
  rw [ha,sub_smul] at hl
  rw [he]
  exact le_sub_comm.mp hl

end NoncommutingTargetRates
