import InteriorStates
import InteriorReadings

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
open CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] {X : T → Sq I} {Y : T → Sq J}
    {τ : Sq I} {σ : Sq J}

variable [Fintype T] [DecidableEq T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ)

def interiorTests : Prop := ∀ b : Set.Ioo (0:ℝ) 1, ∃ t : Set.Ioo (0:ℝ) 1,
  ∃ r : ℝ, 1 < r ∧ cutoff (inside hx hτ t) (inside hy hσ b) r

theorem interior_weak : WeakApprox X Y ↔ interiorTests hx hy hτ hσ := by
  rw [weak_iff_steps hx hy hτ hσ,interiorTests]
  refine forall_congr' fun b => exists_congr fun t => ?_
  exact (strict_gain_one_step
    (fun i => (mixedRows_faithful hx hτ t.2 i).isQuantumState)
    (fun i => (mixedRows_faithful hy hσ b.2 i).isQuantumState)).symm.trans
      (probe_strict (inside hx hτ t) (inside hy hσ b)).symm

theorem interior_formula :
    freeRate X Y = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
      arcInf (inside hx hτ t) (inside hy hσ b) := by
  rw [free_rate_interior hx hy hτ hσ,interiorRate]
  exact iInf_congr fun b => iSup_congr fun t => probe_rate (inside hx hτ t) (inside hy hσ b)

theorem target_formula (h : SameRange Y) :
    asymptoticRateOf (plainBlocks X Y) = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
      arcInf (inside hx hτ t) (inside hy hσ b) :=
  (free_rate_common hx hy h).symm.trans (interior_formula hx hy hτ hσ)

end PacketSystems
