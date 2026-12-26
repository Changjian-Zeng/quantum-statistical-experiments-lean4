import PinTableRepeat
import PhaseRateDouble

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

open AnchorLift

def WeakPowers (w : L → ℝ) (X Y : Packet (Option L)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∃ Γ : CPTPMap (Fin n → X.D) (Fin n → Y.D),
      Γ.apply (tensorPowerMat (X.val none) n) ≤ exp (η*n) • tensorPowerMat (Y.val none) n ∧
      ∀ i, Full Γ (tensorPowerMat (X.val (some i)) n)
        (tensorPowerMat (Y.val (some i)) n) (w i) (η*n)

theorem weighted_powers [Finite L] [Nonempty Y.D] (hw : OpenPowers w) :
    let _ := packetRing hw
    JointGrid.Comparable (Weighted w) (tag w X) (tag w Y) → WeakPowers w X Y := by
  intro inst tests η hη
  let _ := packetAlgebra hw
  obtain ⟨t,ht,lt⟩ := exists_between hη
  let b : ℝ≥0 := ⟨exp t,(exp_pos t).le⟩
  have hb : 1 < b := one_lt_exp_iff.mpr ht
  obtain ⟨z,nz,step⟩ := JointGrid.auxiliary_order (weighted_order hw) (tag_nonzero hw) tests hb
  obtain ⟨A,rfl⟩ := tag_surj w z
  have : Nonempty A.D := tag_nonempty hw nz
  change Weighted w (tag w (X.prod A)) (b • tag w (Y.prod A)) at step
  rw [smul_tag hw (zero_lt_one.trans hb)] at step
  obtain ⟨Φ,p,q⟩ := weighted_tag.mp step
  change Φ.apply (X.val none ⊗ₖ A.val none) ≤ exp t • (Y.val none ⊗ₖ A.val none) at p
  rw [← smul_kronecker] at p
  obtain ⟨H,ph,ha,eq⟩ := weighted_normalize (A.hp none) p
  have all : ∀ᶠ n : ℕ in atTop, ∀ i, Full (withAnchor Φ ha n)
      (tensorPowerMat (X.val (some i)) n) (tensorPowerMat (Y.val (some i)) n)
      (w i) (η*n) := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨lo,hi,ne⟩ := hw i
    have t₀ := q i
    change Full Φ (X.val (some i) ⊗ₖ A.val (some i))
      (exp (-w i * log (exp t) / 2) • (Y.val (some i) ⊗ₖ A.val (some i))) (w i) 0 at t₀
    rw [log_exp] at t₀
    obtain ⟨c,act⟩ := pinned_cost ha ph (A.hp (some i)) lo hi ne ((JointGrid.full_scale hi).mp t₀)
    filter_upwards [JointGrid.absorb_cost lt c] with n hc
    exact (act n).mono hc
  filter_upwards [all] with n g
  refine ⟨withAnchor Φ ha n,?_,g⟩
  unfold AnchorLift.withAnchor
  rw [CPTPMap.comp_apply,CPTPMap.comp_apply,mixed_apply]
  have a := weighted_repeat (X.hp none).posSemidef
    ((Y.hp none).posSemidef.smul (exp_pos t).le) eq n
  apply le_trans (weighted_apply _ a)
  change (binChannel_drop (Fin n → Y.D) A.D).apply
    (tensorPowerMat (exp t • Y.val none) n ⊗ₖ H) ≤ _
  rw [binChannel_drop_tensor, ha.2, one_smul, ArcRates.tensor_scaled,← exp_nat_mul, mul_comm (n:ℝ)]
  exact smul_le_smul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg _)))
    (tensorPowerMat_posSemidef (Y.hp none).posSemidef n).nonneg

end PinnedRates
#print axioms PinnedRates.WeakPowers
#print axioms PinnedRates.weighted_powers
