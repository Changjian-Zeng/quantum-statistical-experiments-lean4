import PinDiffPrepare

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}

def diffFlag (w : L → ℝ) {z : ℝ≥0} (hz : 0 < z) (C : ℝ) :=
  scale w hz (shiftPacket w C)

theorem diff_weaken {G : Type} [Fintype G] [DecidableEq G] {Φ : CPTPMap Unit G}
    {A : Sq Unit} {B : Sq G} {c : ℝ}
    (hu : s < 1) (p : c ≤ 0) (v : Full Φ A B s 0) :
    Full Φ (exp (-s*c/2) • A) B s 0 := by
  have m := pinned_full_input hu ((JointGrid.full_self A s).mono (neg_nonneg.mpr p))
  rw [neg_neg] at m
  have g := m.trans v
  rw [zero_add] at g
  intro J fj dj
  apply (g J).congr
  intro T
  ext ⟨j,a⟩ ⟨k,b⟩ : 1
  rw [JointGrid.amp_apply, JointGrid.amp_apply,CPTPMap.comp_apply,CPTPMap.id_apply]

theorem diff_remainder [Finite L] (hw : OpenPowers w) (Y : Packet (Option L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ (z : ℝ≥0) (hz : 0 < z), z ≤ 1 →
      ∀ (Q : Sq (Fin n → Y.D)) (p : Q.PosDef), Q.trace = (z:ℝ) →
        Pins w (diffFlag w hz (-(n*C))) (diffAnchor (Y.tensor n) p) := by
  obtain ⟨C,hC,h⟩ := diff_prepare hw Y
  refine ⟨C,hC,?_⟩
  intro n hn z hz le Q p tr
  have zp := NNReal.coe_pos.mpr hz
  have hq : IsQuantumState ((z:ℝ)⁻¹ • Q) := by
    refine ⟨(p.smul (inv_pos.mpr zp)).posSemidef,?_⟩
    rw [Matrix.trace_smul,tr,Complex.real_smul,← Complex.ofReal_mul,
      inv_mul_cancel₀ zp.ne', Complex.ofReal_one]
  obtain ⟨Φ,a,f⟩ := h n hn _ hq
  refine ⟨Φ,?_,fun i => ?_⟩
  · change Φ.apply ((z:ℝ) • (1:Sq Unit)) = Q
    rw [← Complex.coe_smul,CPTPMap.apply_smul,a,Complex.coe_smul,smul_inv_smul₀ zp.ne']
  · let U := exp (-w i * (-(n*C)) / 2) • (1:Sq Unit)
    have v : Full Φ U (tensorPowerMat (Y.val (some i)) n) (w i) 0 :=
      pinned_full_input (hw i).2.1 (f i)
    exact diff_weaken (hw i).2.1 (log_nonpos zp.le (NNReal.coe_le_coe.mpr le)) v

end PinnedRates
#print axioms PinnedRates.diffFlag
#print axioms PinnedRates.diff_weaken
#print axioms PinnedRates.diff_remainder