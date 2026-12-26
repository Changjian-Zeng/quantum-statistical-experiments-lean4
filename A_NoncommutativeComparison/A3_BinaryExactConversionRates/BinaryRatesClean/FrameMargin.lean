import FormBase

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

theorem frame_margin {L : Type} [Fintype L] (Y : Packet L) {F : Type} [Fintype F]
    [DecidableEq F] (W : Matrix Y.D F ℂ) {u : ℝ} (hu : 0 < u) :
    ∃ z : ℝ, 0 < z ∧ ∀ i, W * (z • (1 : Sq F)) * Wᴴ ≤ (exp u - 1) • Y.val i := by
  let R (i : L) := CFC.sqrt (Y.val i)
  let A (i : L) := (R i)⁻¹ * W
  let c (i : L) := (A i * (A i)ᴴ).trace.re
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  let C := |b| + 1
  have cp : 0 < C := by unfold C; positivity
  have tp : 0 < exp u - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hu)
  have zp := div_pos tp cp
  refine ⟨_,zp,?_⟩
  intro i
  have e : R i * A i = W := by
    unfold A R
    rw [← Matrix.mul_assoc,form_root_mul_inv (Y.hp i),Matrix.one_mul]
  have h : A i * (A i)ᴴ ≤ c i • (1 : Sq Y.D) := by
    simpa only [Complex.coe_smul] using (loewnerLE_iff_le _ _).mp
      (psd_le_trace_re_smul_one (Matrix.posSemidef_self_mul_conjTranspose (A i)))
  have m := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (R i)
  have er : R i * (R i)ᴴ = Y.val i := by
    unfold R
    rw [form_root_self,CFC.sqrt_mul_sqrt_self _ (Y.hp i).posSemidef.nonneg]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,er,
    ← Matrix.mul_assoc (R i) (A i),e,Matrix.mul_assoc W,← conjTranspose_mul,e] at m
  have ci : c i ≤ C := (hb (Set.mem_range_self i)).trans
    ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one))
  have d := (Matrix.le_iff.mpr m).trans
    (smul_le_smul_of_nonneg_right ci (Y.hp i).posSemidef.nonneg)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  simpa only [smul_smul,div_mul_cancel₀ _ cp.ne'] using smul_le_smul_of_nonneg_left d zp.le

end CongruentForms
#print axioms CongruentForms.frame_margin