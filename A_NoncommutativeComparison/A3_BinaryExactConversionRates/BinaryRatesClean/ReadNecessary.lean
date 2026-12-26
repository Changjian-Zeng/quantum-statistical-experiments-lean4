import ReadScale
import ReadLimit
import ReadTensor

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real Filter
open scoped NNReal
set_option maxHeartbeats 1600000

variable {L : Type} {w : L → ℝ} {X Y : Packet L}

theorem readings_of_unbounded (hw : OpenPowers w)
    (h : ∀ η : ℝ, 0 < η → ∃ n : ℕ, 0 < n ∧
      ∃ Γ : CPTPMap (Fin n → X.D) (Fin n → Y.D),
        ∀ i, Full Γ (tensorPowerMat (X.val i) n) (tensorPowerMat (Y.val i) n) (w i) (η*n)) :
    AllReadings w X Y := by
  intro f r
  apply read_limit (read_nonneg hw r X) (read_nonneg hw r Y)
  intro η hη
  obtain ⟨n,hn,Γ,hΓ⟩ := h η hη
  let c : ℝ≥0 := ⟨exp (η*n),(exp_pos _).le⟩
  have hc : 0 < c := exp_pos _
  have le : f (X.tensor n) ≤ f (Packet.scale w c (Y.tensor n)) := by
    apply r.mono
    refine ⟨Γ,fun i => ?_⟩
    change Full Γ (tensorPowerMat (X.val i) n)
      (exp (-w i * log (exp (η*n)) / 2) • tensorPowerMat (Y.val i) n) (w i) 0
    rw [log_exp]
    exact (full_scale (hw i).2.1).mpr (hΓ i)
  rw [read_scale hw r hc,read_tensor hw r,read_tensor hw r] at le
  exact ⟨n,hn,le⟩

theorem readings_of_large (hw : OpenPowers w)
    (h : ∀ η : ℝ, 0 < η → LargePowers X.val Y.val w η) : AllReadings w X Y := by
  apply readings_of_unbounded hw
  intro η hη
  exact ((eventually_gt_atTop 0).and (h η hη)).exists

end JointGrid
#print axioms JointGrid.readings_of_unbounded
#print axioms JointGrid.readings_of_large
