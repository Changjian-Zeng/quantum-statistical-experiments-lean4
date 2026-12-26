import ReadRate
import ReadNecessary

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory Filter

variable {L : Type} {w : L → ℝ}

theorem fixed_equiv [Finite L] {X Y : Packet L} [Nonempty Y.D]
    (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    (AllReadings w X Y ↔ ∀ t : ℝ, 0 < t → SingleAux X.val Y.val w t) ∧
    ((∀ t : ℝ, 0 < t → SingleAux X.val Y.val w t) ↔
      ∀ η : ℝ, 0 < η → LargePowers X.val Y.val w η) := by
  have forward : AllReadings w X Y → ∀ t : ℝ, 0 < t → SingleAux X.val Y.val w t :=
    fun h _ ht => auxiliary_of_readings hw wp h ht
  have release : (∀ t : ℝ, 0 < t → SingleAux X.val Y.val w t) →
      ∀ η : ℝ, 0 < η → LargePowers X.val Y.val w η :=
    fun h _ hη => remove_aux hw (half_lt_self hη) (h _ (half_pos hη))
  exact ⟨⟨forward,fun h => readings_of_large hw (release h)⟩,
    ⟨release,fun h => forward (readings_of_large hw h)⟩⟩

theorem fixed_single_power [Finite L] {X Y : Packet L} [Nonempty Y.D]
    (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    AllReadings w X Y ↔
      ∀ η : ℝ, 0 < η → ∃ n : ℕ, 0 < n ∧
        ∃ Γ : CPTPMap (Fin n → X.D) (Fin n → Y.D),
          ∀ i, Full Γ (tensorPowerMat (X.val i) n) (tensorPowerMat (Y.val i) n) (w i) (η*n) := by
  refine ⟨?_,readings_of_unbounded hw⟩
  intro h η hη
  exact ((eventually_gt_atTop 0).and (complete_powers hw wp h η hη)).exists

end JointGrid
#print axioms JointGrid.fixed_equiv
#print axioms JointGrid.fixed_single_power
