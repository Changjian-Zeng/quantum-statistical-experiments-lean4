import NcFloorProjection

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

theorem floor_vec_bound {H : Sq D} (hs : Hᴴ = H) (hi : H * H = H)
    {x : D → ℂ} (hx : H *ᵥ x = x) {t : ℝ} (ht : 0 < t) (he : star x ⬝ᵥ x = (t:ℂ)) :
    vecProj x ≤ t • H := by
  let W := t • H - vecProj x
  have hW : Wᴴ = W := by
    unfold W
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hs,(vecProj_posSemidef _).1.eq]
  have h : Wᴴ * W = t • W := by
    rw [hW]
    unfold W
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_smul,hi,floor_vec_left hx,floor_vec_right hs hx,
      floor_vec_square,he,Complex.coe_smul,sub_self,sub_zero,smul_sub]
  have hp : 0 ≤ t • W := h ▸ (posSemidef_conjTranspose_mul_self W).nonneg
  have hp' := smul_nonneg (inv_pos.mpr ht).le hp
  rw [inv_smul_smul₀ ht.ne'] at hp'
  exact sub_nonneg.mp hp'

omit [Fintype D] [DecidableEq D] in
theorem floor_vec_diff (x y : D → ℂ) :
    vecProj (x-y) ≤ (2:ℝ) • vecProj x + (2:ℝ) • vecProj y := by
  have h : (2:ℝ) • vecProj x + (2:ℝ) • vecProj y - vecProj (x-y) = vecProj (x+y) := by
    simp only [vecProj,star_sub,star_add,vecMulVec_sub,sub_vecMulVec,vecMulVec_add,add_vecMulVec,
      two_smul ℝ]
    abel
  rw [← sub_nonneg,h]
  exact (vecProj_posSemidef _).nonneg

variable (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

theorem floor_k_cap [Nonempty U] :
    FloorK U Q ≤ (2:ℝ) • vecProj (FloorVec (1 : Sq (U ⊕ Q))) +
      (1 + 2 * (Fintype.card U : ℝ)) • FloorH U Q := by
  have hq : (Fintype.card Q : ℝ)⁻¹ ≤ 1 := by
    by_cases h : Fintype.card Q = 0
    · simp [h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have hu : vecProj (FloorVec (FloorP U Q)) ≤ (Fintype.card U : ℝ) • FloorH U Q :=
    floor_vec_bound (floor_h_adj U Q) (floor_h_idem U Q) (floor_fixed U Q)
      (by positivity) (by rw [floor_u_dot,Complex.ofReal_natCast])
  have hh := smul_le_smul_of_nonneg_right hq
    (vecProj_posSemidef (FloorVec ((1 : Sq (U ⊕ Q)) - FloorP U Q)) :
      (vecProj (FloorVec (1 - FloorP U Q)) : Sq ((U ⊕ Q) × (U ⊕ Q))).PosSemidef).nonneg
  rw [one_smul,floor_vec_sub] at hh
  have h := (hh.trans (floor_vec_diff _ _)).trans
    (add_le_add le_rfl (smul_le_smul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)))
  rw [add_smul,one_smul,mul_smul,add_left_comm]
  exact add_le_add le_rfl h

end NoncommutingTargetRates
