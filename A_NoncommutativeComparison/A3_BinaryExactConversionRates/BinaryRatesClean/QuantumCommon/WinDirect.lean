import QuantumCommon.WinMirror
import QuantumCommon.WinTransfer
import QuantumCommon.WinSpec
import QuantumCommon.WinEight

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


theorem winEight_control : WinControl 8 binG :=
  ⟨winG_mono, fun _ hu => winEight_extend winEight_low hu⟩

variable {U V I : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableEq I]
  {A : Sq U} {B : Sq V} {J : Matrix U I ℂ} {L : Matrix V I ℂ} {K : ℕ}

theorem winDirect_strict (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hs : BinScreen A B J L K) (hk : K ≤ 8) (t : ℝ) (ht : 0 < t) :
    (Jᴴ * (A + t • 1)⁻¹ * J - Lᴴ * (B + t • 1)⁻¹ * L).PosDef := by
  have hp : A.PosDef ∧ B.PosDef := by obtain ⟨ha,hb,_⟩ := hs; exact ⟨ha,hb⟩
  have h := winScreen winEight_control hk hp.1 hp.2 hj hl hs ht
  unfold winEval at h
  rw [← winSpec hp.1 J ht, ← winSpec hp.2 L ht, ← smul_sub] at h
  simpa only [inv_smul_smul₀ ht.ne'] using h.smul (inv_pos.mpr ht)

theorem winDirect [Fintype I] (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hs : BinScreen A B J L K) (hk : K ≤ 8) :
    ∃ T : Matrix V U ℂ, T * J = L ∧ (1-T*Tᴴ).PosSemidef ∧ (B-T*A*Tᴴ).PosSemidef := by
  have hp : A.PosDef ∧ B.PosDef := by obtain ⟨ha,hb,_⟩ := hs; exact ⟨ha,hb⟩
  exact (binInterpolation hp.1.posSemidef hp.2.posSemidef hj).mp
    (fun t ht => (winDirect_strict hj hl hs hk t ht).posSemidef)

theorem winDirect_exact [Fintype I] (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hs : BinScreen A B J L K) (hk : K ≤ 8) :
    ∃ T : CPTPMap U V, T.apply A = B ∧
      ∀ Z : Sq I, T.apply (J * Z * Jᴴ) = L * Z * Lᴴ := by
  obtain ⟨R,hr,hc,hd⟩ := winDirect hj hl hs hk
  obtain ⟨T,ht,hm⟩ := binChannel_complete ha hb (c := 1) le_rfl hj hl hr hc
    (by simpa only [Complex.ofReal_one,one_smul] using hd)
  simp only [Complex.ofReal_one,one_smul] at hm
  exact ⟨T,binFlag_equal ⟨T.apply_posSemidef ha.1,(T.apply_trace _).trans ha.2⟩ hb hm, ht⟩
end QuantumCommon
