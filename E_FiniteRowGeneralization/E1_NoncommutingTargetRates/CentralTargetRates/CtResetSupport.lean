import CtResetLimit

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

variable {γ : ℝ}

omit [DecidableEq J] in
theorem depol_state {A U : Sq J} (ha : IsQuantumState A) (hu : IsQuantumState U)
    (hg : 0 < γ) (hg' : γ < 1) : IsQuantumState (LocalDepol γ U A) := by
  dsimp only
  rw [ha.2,one_smul]
  refine ⟨((ha.1.smul (sub_nonneg.mpr hg'.le)).add (hu.1.smul hg.le)),?_⟩
  rw [trace_add,trace_smul,trace_smul,ha.2,hu.2,← add_smul,sub_add_cancel,one_smul]

omit [DecidableEq J] in
theorem weighted_state {R : D → Sq J} {q : D → ℝ} (hr : ∀ a, IsQuantumState (R a))
    (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1) :
    IsQuantumState (∑ a, q a • R a) := by
  refine ⟨Matrix.posSemidef_sum _ fun a _ => (hr a).1.smul (hq a),?_⟩
  simp only [trace_sum,trace_smul,(hr _).2,← sum_smul,hs,one_smul]

omit [DecidableEq J] in
theorem positive_scale_range {M : Sq J} {s : ℝ} (hs : 0 < s) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range (s • M).mulVecLin := by
  rintro _ ⟨v,rfl⟩
  exact ⟨s⁻¹ • v,by rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,mulVec_smul,
    smul_inv_smul₀ hs.ne']⟩

theorem depol_range (hs : Slots Y B) (a : D) {A : Sq J} (ha : IsQuantumState A)
    (hf : B a * A = A) (hg : 0 < γ) (hg' : γ < 1) :
    LinearMap.range (LocalDepol γ (SlotWhite (B a)) A).mulVecLin =
      LinearMap.range (B a).mulVecLin := by
  dsimp only
  rw [ha.2,one_smul]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨((1-γ) • A + γ • ((B a).trace.re)⁻¹ • B a) *ᵥ v,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,hf,hs.idem]
  · have ht := (slot_dims hs a).1
    have hu := (slot_white hs a).1.smul hg.le
    refine (positive_scale_range (M := B a) (inv_pos.mpr ht)).trans
      ((positive_scale_range hg).trans ?_)
    exact domain_range hu (((ha.1.smul (sub_nonneg.mpr hg'.le)).add hu))
      (domain_of_le (by rw [add_sub_cancel_right]; exact ha.1.smul (sub_nonneg.mpr hg'.le)))

theorem slot_support (hs : Slots Y B) (i : T) {q : D → ℝ} (R : D → Sq J)
    (hq : ∀ a, 0 ≤ q a) (ha : ∀ a, B a * Y i = 0 → q a = 0)
    (hb : ∀ a, B a * Y i ≠ 0 → 0 < q a)
    (hr : ∀ a, IsQuantumState (R a))
    (hf : ∀ a, LinearMap.range (R a).mulVecLin = LinearMap.range (B a).mulVecLin) :
    LinearMap.range (∑ a, q a • R a).mulVecLin = LinearMap.range (Y i).mulVecLin := by
  apply le_antisymm
  · apply calib_sum_range
    intro a
    by_cases hz : B a * Y i = 0
    · simp [ha a hz]
    refine le_trans ?_ ((hf a).le.trans (slot_range hs i a hz))
    rintro _ ⟨v,rfl⟩
    exact ⟨q a • v,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_smul,smul_mulVec]⟩
  · have hy : (Y i) = ∑ a, B a * Y i := by rw [← Matrix.sum_mul,hs.sum,Matrix.one_mul]
    conv_lhs => rw [hy]
    apply calib_sum_range
    intro a
    by_cases hz : B a * Y i = 0
    · simp [hz]
    have hn (b : D) := (hr b).1.smul (hq b)
    have hle : q a • R a ≤ ∑ b, q b • R b :=
      single_le_sum (f := fun b => q b • R b) (fun b _ => (hn b).nonneg) (mem_univ a)
    have hd := domain_range (hn a) (Matrix.posSemidef_sum _ fun b _ => hn b)
      (domain_of_le (Matrix.le_iff.mp hle))
    rw [mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans
      ((hf a).ge.trans ((positive_scale_range (hb a hz)).trans hd))

end CentralTargetRates
