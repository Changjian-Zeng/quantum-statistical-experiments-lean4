import QuantumCommon.WinJoint
import QuantumCommon.WinMomentBlocks

/-! A finite length guarantee with the joint presentation fixed before repetition. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker
set_option maxHeartbeats 1300000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m N t : ℕ} {c : ℝ}

/-- All constants on the right are determined by the original presentation,
    the two dyadic upper bounds and the source miss probability. -/
theorem winMoment_joint (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hu : binFailure X < 1) (w : WinJoint X Y n m c) (hw : w.width N) (hc : c ≤ 2^t) :
    let q := binFailure X
    let start := binFlagCount 2 q + 3 * (t+3+N)^3 * binFlagCount (3/2) q
    let repair := binFlagCount c q + binFlagCount (w.dim:ℝ) q + 4 * binFlagCount 2 q
    ∃ p : ℕ, 8*c ≤ 2^p ∧ (2:ℝ)^p < 16*c ∧ p ≤ t+3 ∧
      ∀ k l : ℕ, start + (n+repair)*k ≤ l →
        Exact (fun i => tensorPowerMat (X i) l)
          (fun i => tensorPowerMat (Y i) (m*k) ⊗ₖ binPair (binLength (p+N)) i) ∧
        plainBlocks X Y l (m*k) := by
  obtain ⟨p,hl,hr⟩ := winMoment_shift w.scale
  obtain ⟨h⟩ := winJoint_fixed w hl hw
  have he : (1:ℝ) ≤ (w.dim:ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := w.W × w.F))
  have hp := winMoment_shift_le hr hc
  exact ⟨p,hl,hr,hp,winMoment_blocks hx hy hu w.scale he hr (Nat.add_le_add_right hp N) h⟩

end QuantumCommon
