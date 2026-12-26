import QuantumCommon.WinLift
import QuantumCommon.WinNorm
import QuantumCommon.WinNormRead
import QuantumCommon.WinNormBlocks

/-! A positive table is equivalent to exact conversion with its specified
    normalized auxiliary pair. The same pair is returned in product form. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker

set_option maxHeartbeats 1200000

variable {U V D : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Fintype D] [DecidableEq D]
  {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}
  {a w : D → ℝ}

omit [Fintype U] [DecidableEq U] in
theorem winNormAux_tensor (A : Sq U) (J : Matrix U Unit ℂ) (a w : D → ℝ) :
    (fun i => ![A, J*Jᴴ] i ⊗ₖ winNormAux a w i) =
      ![A ⊗ₖ realDiag (winNormD a), winLift J (winNormE w) * (winLift J (winNormE w))ᴴ] := by
  rw [winLift_pure]
  funext i
  fin_cases i <;> rfl

variable [Nonempty D]

omit [DecidableEq U] in
theorem winNormAux_product (hA : IsQuantumState A) (ha : ∀ i, 0 < a i) :
    IsQuantumState (A ⊗ₖ realDiag (winNormD a)) := by
  have hd : IsQuantumState (realDiag (winNormD a)) := winNormAux_states ha ha 0
  exact ⟨hA.1.kronecker hd.1, by rw [trace_kronecker, hA.2, hd.2, one_mul]⟩

theorem winNormAux_read (hA : A.PosSemidef) (J : Matrix U Unit ℂ)
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) {v : ℝ} (hv : 0 < v) :
    winRead (A ⊗ₖ realDiag (winNormD a)) (winLift J (winNormE w)) v =
      ∑ i, winNormD w i * winRead A J (v * winNormD a i) := by
  rw [winRead_lift hA (fun i => (winNormD_pos ha i).le) J _ hv.le]
  simp only [winNormE_weight hw, Complex.ofReal_re]

theorem winTbl_exact_iff (hA : IsQuantumState A) (hB : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    winTbl A J B L a w ↔
      Exact (fun i => ![A, J*Jᴴ] i ⊗ₖ winNormAux a w i)
        (fun i => ![B, L*Lᴴ] i ⊗ₖ winNormAux a w i) := by
  rw [winTbl_norm_iff ha hw, winNormAux_tensor, winNormAux_tensor,
    winRead_exact_iff (winNormAux_product hA ha) (winNormAux_product hB ha)
      ((winLift_gram J (winNormE_unit hw)).trans hj) ((winLift_gram L (winNormE_unit hw)).trans hl)]
  constructor
  · intro h v hv
    rw [winNormAux_read hB.1 L ha hw hv, winNormAux_read hA.1 J ha hw hv]
    exact h.test v hv
  · intro h
    refine ⟨winNormD_pos ha, winNormD_pos hw, fun v hv => ?_⟩
    simpa only [winNormAux_read hB.1 L ha hw hv, winNormAux_read hA.1 J ha hw hv] using h v hv

theorem winTbl.exact (h : winTbl A J B L a w)
    (hA : IsQuantumState A) (hB : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1) :
    Exact (fun i => ![A, J*Jᴴ] i ⊗ₖ winNormAux a w i)
      (fun i => ![B, L*Lᴴ] i ⊗ₖ winNormAux a w i) :=
  (winTbl_exact_iff hA hB hj hl h.pos h.weight).mp h

end QuantumCommon
