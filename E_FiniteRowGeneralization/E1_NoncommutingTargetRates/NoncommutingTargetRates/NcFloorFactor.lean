import NcFloorNorm

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {A K C W : Sq D} {μ : ℝ}

structure FloorFactor (K A : Sq D) (μ : ℝ) (C W : Sq D) : Prop where
  pos : 0 < μ
  root : C * Cᴴ = A
  solve : C * W = K
  adj : Kᴴ = K
  small : ‖W‖ * ‖W‖ ≤ μ⁻¹
  cap : W * A * Wᴴ ≤ 1

theorem floor_root (T : Sq D) (hp : 0 < μ) (h : μ • (1:Sq D) ≤ T) :
    ∃ B W : Sq D, B * Bᴴ = T ∧ B * W = 1 ∧ W * T * Wᴴ = 1 := by
  have ht : T.PosDef := by
    have ht' := (PosDef.one.smul hp).add_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
    rwa [add_sub_cancel] at ht'
  let B := CFC.sqrt T
  have hs : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).1.eq
  have he : B * B = T := CFC.sqrt_mul_sqrt_self _ ht.posSemidef.nonneg
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_mul_self_iff.mp (he.symm ▸ ht.isUnit))
  refine ⟨B,B⁻¹,by rw [hs,he],Matrix.mul_nonsing_inv B hu,?_⟩
  have hw := Matrix.nonsing_inv_mul B hu
  conv_lhs => arg 1; arg 2; rw [← he]
  rw [← Matrix.mul_assoc,hw,Matrix.one_mul]
  have he' := congrArg Matrix.conjTranspose hw
  rwa [conjTranspose_mul,hs,conjTranspose_one] at he'

theorem floor_factor (hs : Kᴴ = K) (hi : K*K = K) (hl : K*A = A) (hr : A*K = A)
    (hp : 0 < μ) (ho : μ • K ≤ A) :
    ∃ C W : Sq D, FloorFactor K A μ C W := by
  have hz : 0 ≤ 1-K := by
    have h := posSemidef_conjTranspose_mul_self (1-K)
    rwa [conjTranspose_sub,conjTranspose_one,hs,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero,← Matrix.nonneg_iff_posSemidef] at h
  let T := A + μ • (1-K)
  have ha : A ≤ T := le_add_of_nonneg_right (smul_nonneg hp.le hz)
  have ht : μ • (1:Sq D) ≤ T := by
    have h := add_le_add_left ho (μ • (1-K))
    rwa [← smul_add,add_sub_cancel] at h
  obtain ⟨B,W,hb,hw,he⟩ := floor_root T hp ht
  refine ⟨K*B,W,hp,?_,by rw [Matrix.mul_assoc,hw,Matrix.mul_one],hs,?_,
    (floor_sandwich_le ha W).trans_eq he⟩
  · rw [conjTranspose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc B,hb]
    unfold T
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,hi,sub_self,
      smul_zero,add_zero,hr,hl]
  have h := floor_sandwich_le ht W
  rw [he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at h
  have h' := (floor_norm_iff _ (posSemidef_self_mul_conjTranspose W) (inv_pos.mpr hp).le).mpr
    (floor_order_convert hp h)
  have hw' := l2_opNorm_conjTranspose_mul_self Wᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at hw'
  rwa [hw'] at h'

end NoncommutingTargetRates
