import QuantumCommon.JdPositiveStep

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {k : ℕ}

theorem jdInitial_below (hb : B.IsHermitian) (he : B*B = B)
    (ha : 0 ≤ A) (hf : A*B = B) : B ≤ A := by
  have hr := congrArg Matrix.conjTranspose hf
  rw [conjTranspose_mul,hb.eq,ha.posSemidef.isHermitian.eq] at hr
  have h := (ha.posSemidef.mul_mul_conjTranspose_same (1-B)).nonneg
  rw [conjTranspose_sub,conjTranspose_one,hb.eq,Matrix.sub_mul,Matrix.one_mul,hr,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hf,he,sub_self,sub_zero] at h
  exact sub_nonneg.mp h

omit [Fintype I] in
theorem jdInitial_union (P : Fin k → Sq I) (hs : 1-B ≤ ∑ i, (1-P i)) :
    ∑ i, P i ≤ ((k:ℝ)-1) • (1:Sq I) + B := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hs
  rw [sub_smul,one_smul,Nat.cast_smul_eq_nsmul]
  exact (le_sub_comm.mp hs).trans_eq (by abel)

/-- Initial value on both sectors, with no commutation hypothesis once
    the union bound and the action on the common projection are known. -/
theorem jdInitial_projection (P : Fin k → Sq I) (hk : 1 ≤ k)
    (hb : B.IsHermitian) (he : B*B = B) (hp : ∀ i, 0 ≤ P i)
    (hf : ∀ i, P i*B = B) (hs : 1-B ≤ ∑ i, (1-P i)) :
    JdSector B ((k:ℝ)⁻¹ • (1+∑ i,P i)) (1+(k:ℝ)⁻¹) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hlow : (1+(k:ℝ)) • B ≤ 1+∑ i,P i := by
    rw [add_smul,one_smul,Nat.cast_smul_eq_nsmul]
    have hl := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => jdInitial_below hb he (hp i) (hf i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hl
    exact add_le_add (jdPositive_proj hb he).2 hl
  have hhi : 1 + ∑ i, P i ≤ (k:ℝ) • (1:Sq I) + B := by
    refine (add_le_add_right (jdInitial_union P hs) 1).trans_eq ?_
    rw [sub_smul,one_smul]
    abel
  have hc : (k:ℝ)⁻¹ * (1+k) = 1+(k:ℝ)⁻¹ := by
    rw [mul_add,mul_one,inv_mul_cancel₀ hk'.ne',add_comm]
  unfold JdSector
  have hcast : (1+(k:ℝ)⁻¹) • B = (((1+(k:ℝ)⁻¹):ℝ):ℂ) • B := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [← hcast]
  constructor
  · rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.sum_mul]
    simp only [hf,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ,← hc,mul_smul,add_smul,one_smul]
  constructor
  · have hl := smul_le_smul_of_nonneg_left hlow (inv_nonneg.mpr hk'.le)
    rw [smul_smul,hc] at hl
    exact sub_nonneg.mpr hl
  · have hh := smul_le_smul_of_nonneg_left hhi (inv_nonneg.mpr hk'.le)
    rw [smul_add _ ((k:ℝ) • (1:Sq I)) B,smul_smul,inv_mul_cancel₀ hk'.ne',one_smul] at hh
    rw [sub_le_iff_le_add]
    exact hh.trans_eq (by rw [add_smul,one_smul]; abel)

end QuantumCommon
