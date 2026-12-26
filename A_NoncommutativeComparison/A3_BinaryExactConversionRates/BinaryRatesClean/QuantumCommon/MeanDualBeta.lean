import QuantumCommon.MeanDualLoss
import QuantumCommon.OrderShortCritical

/-! At a unit endpoint, all admissible second-row scales are determined
by the order B ≥ y A. Congruences preserving normalization and the unit
endpoint preserve even the full set of scales. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem mean_unit_scales {I : Type} [Fintype I] {A B : Sq I} (ha : IsQuantumState A)
    (he : commonProfile A B 0 = 1) :
    shortScales A B = {y : ℝ | 0 < y ∧ (B - (y:ℂ) • A).PosSemidef} := by
  ext y
  unfold shortScales
  simp only [he,Complex.ofReal_one,one_smul,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,hy,W,hw,hA,hB⟩
    have e := short_eq_of_order hA (by rw [ha.2,hw.2])
    exact ⟨hy,by rwa [e]⟩
  · rintro ⟨hy,hB⟩
    exact ⟨zero_lt_one,hy,A,ha,by rw [sub_self]; exact PosSemidef.zero,hB⟩

theorem mean_unit_congruence {I : Type} [Fintype I] [DecidableEq I] {V A B C D : Sq I}
    (hv : IsUnit V) (ha : IsQuantumState A) (hc : IsQuantumState C)
    (h : commonProfile A B 0 = 1) (g : commonProfile C D 0 = 1)
    (ea : C = V * A * Vᴴ) (eb : D = V * B * Vᴴ) :
    shortScales A B = shortScales C D := by
  rw [mean_unit_scales ha h,mean_unit_scales hc g]
  ext y
  have e : D - (y:ℂ) • C = V * (B - (y:ℂ) • A) * Vᴴ := by
    rw [ea,eb,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  constructor
  · rintro ⟨hy,hb⟩
    exact ⟨hy,by rw [e]; exact hb.mul_mul_conjTranspose_same V⟩
  · rintro ⟨hy,hd⟩
    have h' := hd.mul_mul_conjTranspose_same V⁻¹
    have hv' := Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv)
    rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,hv',Matrix.one_mul,Matrix.mul_assoc,
      ← conjTranspose_mul,hv',conjTranspose_one,Matrix.mul_one] at h'
    exact ⟨hy,h'⟩

theorem mean_frame_scales {u v : ℝ} (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    let A := meanOutput u v (4/5)
    let B := meanOutput u v (1/5)
    shortScales criticalA criticalB = shortScales A B ∧
    shortScales criticalB criticalA = shortScales B A := by
  intro A B
  obtain ⟨_,_,ha,hb,_,_,_,_,hp,_⟩ := mean_path_loss hv hu e
  have h : commonProfile A B 0 = 1 :=
    (hp 0 ⟨le_rfl,zero_le_one⟩).symm.trans critical_zero
  have g : commonProfile B A 0 = 1 := by
    rw [← profile_one_swap ha.1.posSemidef hb.1.posSemidef,
      ← hp 1 ⟨zero_le_one,le_rfl⟩,critical_one]
  exact ⟨mean_unit_congruence (mean_frame_unit hv hu) criticalA_state ha.isQuantumState
    critical_zero h rfl rfl,
    mean_unit_congruence (mean_frame_unit hv hu) criticalB_state hb.isQuantumState
      critical_reverse_zero g rfl rfl⟩

theorem mean_frame_beta {u v : ℝ} (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    let A := meanOutput u v (4/5)
    let B := meanOutput u v (1/5)
    shortBeta criticalA criticalB = shortBeta A B ∧
    shortBeta criticalB criticalA = shortBeta B A := by
  obtain ⟨h,g⟩ := mean_frame_scales hv hu e
  exact ⟨congrArg sSup h,congrArg sSup g⟩

end QuantumCommon
