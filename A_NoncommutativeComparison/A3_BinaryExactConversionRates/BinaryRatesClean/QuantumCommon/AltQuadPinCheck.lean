import QuantumCommon.AltQuadPin
import QuantumCommon.AltQuadPhase
import QuantumCommon.AltCheck
import QuantumCommon.AltSepGram

/-! A one-term obstruction and the exact threshold for an explicit pair. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 450000

def altPinSource : WinFace (altPinPair (9/16)) := altPinFace (by norm_num) (by norm_num)
def altPinTarget : WinFace (altPinPair (1/16)) := altPinFace (by norm_num) (by norm_num)

theorem altPin_threshold (c : ℝ) :
    (∃ Ψ, WinMeets altPinSource altPinTarget Ψ c) ↔ 9 ≤ c := by
  unfold altPinSource altPinTarget
  rw [altPinFace_feasible]
  norm_num

theorem altPin_grid_threshold {c : ℝ} (hc : 0 < c) :
    (∃ C, WinSDP altPinSource altPinTarget c (winNetNat 2) C) ↔ 9 ≤ c := by
  unfold altPinSource altPinTarget
  rw [altPinFace_grid _ _ _ _ hc _ ⟨_,altPhase_half_mem,by norm_num⟩]
  norm_num

theorem altPin_no_channel : ¬ ∃ Ψ, WinMeets altPinSource altPinTarget Ψ 1 := by
  rw [altPin_threshold]
  norm_num

theorem altPin_no_matrix : ∀ C, ¬ WinSDP altPinSource altPinTarget 1 (winNetNat 2) C := by
  rw [← not_exists, altPin_grid_threshold one_pos]
  norm_num

theorem altPin_half_source :
    altPinSource.columnᴴ * mpow (altPinPair (9/16) 0) (1/2) * altPinSource.column =
      (3/4:ℝ) • (1 : Sq altPinSource.W) := by
  have h : (9/16:ℝ) ^ (1/2:ℝ) = 3/4 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  rw [← h]
  exact altPinFace_power (p := 9/16) (by norm_num) (by norm_num) _

theorem altPin_half_target :
    altPinTarget.columnᴴ * mpow (altPinPair (1/16) 0) (1/2) * altPinTarget.column =
      (1/4:ℝ) • (1 : Sq altPinTarget.W) := by
  have h : (1/16:ℝ) ^ (1/2:ℝ) = 1/4 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  rw [← h]
  exact altPinFace_power (p := 1/16) (by norm_num) (by norm_num) _

theorem altPin_matrix {C} (hC : C ∈ altDomain altPinSource altPinTarget) :
    altMatrix altPinSource altPinTarget 1 (-1/2) C = -1 := by
  obtain ⟨Ψ,rfl,_⟩ := winSDP_iff.mp hC
  have hd (a : ℝ) : meanDualApply Ψ (a • (1 : Sq altPinTarget.W)) =
      a • (1 : Sq altPinSource.W) := by
    simp only [meanDualApply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Finset.smul_sum, Ψ.trace_preserving]
  unfold altMatrix
  dsimp only
  rw [show ((-1/2:ℚ):ℝ)⁻¹ = -2 by norm_num, show -((-1/2:ℚ):ℝ) = 1/2 by norm_num,
    winDual_eq, Real.one_rpow, one_smul, altPin_half_source, altPin_half_target, hd]
  module

def altPinLabel : Fin 1 → winNetNat 2 := fun _ => ⟨-1/2, altPhase_half_mem⟩

def altPinVector : Fin 1 → altPinSource.W → ℚ × ℚ := fun _ _ => (1,0)

theorem altPin_sum {C} (hC : C ∈ altDomain altPinSource altPinTarget) :
    altSum altPinSource altPinTarget 1 altPinLabel altPinVector C = -1 := by
  let _ : Unique altPinSource.W := inferInstanceAs (Unique Unit)
  have he : altRatVec (altPinVector 0) = (fun _ => (1:ℂ)) := by
    funext i
    apply Complex.ext <;> simp [altRatVec,altPinVector]
  rw [altSum,Fin.sum_univ_one,he,altQuad]
  change (star (fun _ : altPinSource.W => (1:ℂ)) ⬝ᵥ
    (altMatrix altPinSource altPinTarget 1 (-1/2) C *ᵥ fun _ => (1:ℂ))).re = -1
  rw [altPin_matrix hC,neg_mulVec,one_mulVec]
  simp [dotProduct]

theorem altPin_trace_one {I : Type} [Fintype I] [DecidableEq I] [Unique I]
    {M : Sq I} (h : M.trace = 1) : M = 1 := by
  ext i j : 1
  rw [Unique.eq_default i,Unique.eq_default j,Matrix.one_apply_eq]
  simpa [Matrix.trace] using h

theorem altPin_check :
    altCheck altPinSource altPinTarget 1 altPinLabel altPinVector 0 = 1 := by
  let _ : Unique altPinSource.W := inferInstanceAs (Unique Unit)
  let _ : Unique (altPinSource.W × altPinTarget.W) :=
    ⟨⟨((),())⟩, fun x => Subsingleton.elim (α := Unit × Unit) x ((),())⟩
  obtain ⟨C,hC⟩ := altDomain_nonempty
    (altPinPair_state (p := 9/16) (by norm_num) (by norm_num))
    (altPinPair_state (p := 1/16) (by norm_num) (by norm_num)) altPinSource altPinTarget
  have hs := ((altDomain_slice _ _ _).mp hC).1
  have h1 : C = 1 := altPin_trace_one (by rw [hs.2]; simp)
  let F := altSum altPinSource altPinTarget 1 altPinLabel altPinVector
  let G := altAugment altPinSource altPinTarget F 0
  let d := (Fintype.card altPinSource.W : ℝ)
  have hd : 0 < d := by simp [d]
  have hf := altSlack_trace G
    (altAugment_line _ _ F (altSum_line _ _ _ _ _) 0) hd 0 hs
  have he : G C = -1 :=
    (altAugment_on _ _ F 0 hC).trans (altPin_sum hC)
  rw [he,h1,Matrix.mul_one] at hf
  change altSlack G d 0 = 1
  apply altPin_trace_one
  apply Complex.ext
  · simpa using hf
  · have hi := altTrace_real (altSlack_hermitian G d 0) isHermitian_one
    simpa using hi

theorem altPin_box :
    altBoxCheck (altCheck altPinSource altPinTarget 1 altPinLabel altPinVector 0) 0 1 := by
  have hz : altRatMatrix (I := altPinSource.W × altPinTarget.W) 0 = 0 := by
    ext i j : 1
    apply Complex.ext <;> simp [altRatMatrix,altRatVec]
  rw [altPin_check]
  simp [altBoxCheck,hz]

theorem altPin_fails : AltFails altPinSource altPinTarget 1 (winNetNat 2) := by
  refine ⟨1, Nat.le_add_left _ _, altPinLabel,altPinVector,0,?_⟩
  rw [altPin_check]
  exact PosDef.one

end QuantumCommon
