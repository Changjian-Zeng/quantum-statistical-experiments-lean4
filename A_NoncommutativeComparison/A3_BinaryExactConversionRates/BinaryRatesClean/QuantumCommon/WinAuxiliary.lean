import QuantumCommon.WinDouble
import QuantumCommon.WinTen

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


theorem winTen_control : WinControl 10 winDouble := by
  refine ⟨?_,fun _ hu => winTen_extend winTen_low hu⟩
  intro x y hx h
  exact add_le_add (winG_mono x y hx h)
    (winG_mono _ _ (by positivity) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)))

variable {U V I : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableEq I]
  {A : Sq U} {B : Sq V} {J : Matrix U I ℂ} {L : Matrix V I ℂ} {K : ℕ}

theorem winAux_strict (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hs : BinScreen A B J L K) (hk : K ≤ 10) (t : ℝ) (ht : 0 < t) :
    ((winLift J binTwoE)ᴴ * (A ⊗ₖ realDiag winD + t • 1)⁻¹ * winLift J binTwoE -
      (winLift L binTwoE)ᴴ * (B ⊗ₖ realDiag winD + t • 1)⁻¹ * winLift L binTwoE).PosDef := by
  have hp : A.PosDef ∧ B.PosDef := by obtain ⟨ha,hb,_⟩ := hs; exact ⟨ha,hb⟩
  have h := winScreen winTen_control hk hp.1 hp.2 hj hl hs (show 0 < 17/16*t by positivity)
  rw [← winDouble_spec hp.1 J ht, ← winDouble_spec hp.2 L ht, ← smul_sub] at h
  have hpos : 0 < 2*t := by positivity
  simpa only [inv_smul_smul₀ hpos.ne'] using h.smul (inv_pos.mpr hpos)

omit [DecidableEq U] in
theorem winAux_state (ha : IsQuantumState A) : IsQuantumState (A ⊗ₖ realDiag winD) := by
  have h : IsQuantumState (realDiag winD) := winAux_states 0
  exact ⟨ha.1.kronecker h.1,by rw [trace_kronecker, ha.2,h.2,mul_one]⟩

theorem winAux_contract [Fintype I] (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hs : BinScreen A B J L K) (hk : K ≤ 10) :
    ∃ T : Matrix (V × Fin 2) (U × Fin 2) ℂ,
      T * winLift J binTwoE = winLift L binTwoE ∧ (1-T*Tᴴ).PosSemidef ∧
      (B ⊗ₖ realDiag winD - T*(A ⊗ₖ realDiag winD)*Tᴴ).PosSemidef := by
  have hp : A.PosDef ∧ B.PosDef := by obtain ⟨ha,hb,_⟩ := hs; exact ⟨ha,hb⟩
  have h : IsQuantumState (realDiag winD) := winAux_states 0
  exact (binInterpolation (hp.1.posSemidef.kronecker h.1) (hp.2.posSemidef.kronecker h.1)
    ((winLift_gram J binTwoE_unit).trans hj)).mp
    (fun t ht => (winAux_strict hj hl hs hk t ht).posSemidef)

theorem winAux_exact [Fintype I] (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hs : BinScreen A B J L K) (hk : K ≤ 10) :
    ∃ T : CPTPMap (U × Fin 2) (V × Fin 2), T.apply (A ⊗ₖ winAux 0) = B ⊗ₖ winAux 0 ∧
      ∀ Z : Sq I, T.apply ((J*Z*Jᴴ) ⊗ₖ winAux 1) = (L*Z*Lᴴ) ⊗ₖ winAux 1 := by
  obtain ⟨R,hr,hc,hd⟩ := winAux_contract hj hl hs hk
  obtain ⟨T,ht,hm⟩ := binChannel_complete (winAux_state ha) (winAux_state hb) (c := 1) le_rfl
    ((winLift_gram J binTwoE_unit).trans hj) ((winLift_gram L binTwoE_unit).trans hl) hr hc
    (by simpa only [Complex.ofReal_one,one_smul] using hd)
  simp only [Complex.ofReal_one,one_smul] at hm
  have he := binFlag_equal ⟨T.apply_posSemidef (winAux_state ha).1,
    (T.apply_trace _).trans (winAux_state ha).2⟩ (winAux_state hb) hm
  refine ⟨T,he,fun Z => ?_⟩
  simpa only [winLift_apply,show winAux 1 = vecProj binTwoE from rfl] using ht Z
end QuantumCommon
