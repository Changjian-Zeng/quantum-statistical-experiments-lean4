import NcFloorVectors

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

omit [Fintype U] in
theorem floor_k_adj : (FloorK U Q)ᴴ = FloorK U Q := by
  rw [conjTranspose_add,floor_h_adj,conjTranspose_smul,star_trivial,
    (vecProj_posSemidef _).1.eq]

theorem floor_hk : FloorH U Q * FloorK U Q = FloorH U Q := by
  rw [Matrix.mul_add,floor_h_idem,Matrix.mul_smul,vecProj,mul_vecMulVec,floor_q_orth]
  simp

theorem floor_kh : FloorK U Q * FloorH U Q = FloorH U Q := by
  have h := congrArg Matrix.conjTranspose (floor_hk U Q)
  rwa [conjTranspose_mul,floor_k_adj,floor_h_adj] at h

theorem floor_kq : FloorK U Q *ᵥ FloorVec (1 - FloorP U Q) = FloorVec (1 - FloorP U Q) := by
  rw [add_mulVec,floor_q_orth,zero_add,smul_mulVec,floor_vec_act,floor_q_dot]
  by_cases h : Fintype.card Q = 0
  · have hz := dotProduct_star_self_eq_zero.mp ((floor_q_dot U Q).trans (by rw [h,Nat.cast_zero]))
    rw [hz,smul_zero,smul_zero]
  rw [Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by exact_mod_cast h) _

theorem floor_kv : FloorK U Q *ᵥ FloorVec (1 : Sq (U ⊕ Q)) = FloorVec (1 : Sq (U ⊕ Q)) := by
  have hf : FloorK U Q *ᵥ FloorVec (FloorP U Q) = FloorVec (FloorP U Q) := by
    rw [← floor_fixed U Q,Matrix.mulVec_mulVec,floor_kh]
  have h := floor_kq U Q
  rw [floor_vec_sub,Matrix.mulVec_sub,hf] at h
  exact sub_left_inj.mp h

theorem floor_k_idem : FloorK U Q * FloorK U Q = FloorK U Q := by
  rw [Matrix.mul_add,floor_kh,Matrix.mul_smul,floor_vec_left (floor_kq U Q)]

theorem floor_k_psd : (FloorK U Q).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (FloorK U Q)
  rwa [floor_k_adj,floor_k_idem] at h

theorem floor_k_choi (γ : ℝ) :
    FloorK U Q * choiOnPairs (FloorMap U Q γ) = choiOnPairs (FloorMap U Q γ) := by
  rw [floor_choi,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    floor_vec_left (floor_kv U Q),floor_kh]

theorem floor_choi_k (γ : ℝ) :
    choiOnPairs (FloorMap U Q γ) * FloorK U Q = choiOnPairs (FloorMap U Q γ) := by
  rw [floor_choi,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    floor_vec_right (floor_k_adj U Q) (floor_kv U Q),floor_hk]

end NoncommutingTargetRates
