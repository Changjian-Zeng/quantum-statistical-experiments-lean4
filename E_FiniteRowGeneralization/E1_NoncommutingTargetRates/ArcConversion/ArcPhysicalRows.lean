import PacketArcThreshold

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {T : Type}

open scoped ENNReal
open CatalystCenterPetz (asymptoticRateOf)

/-- Both changes of support are reversible by physical channels.
    A probe uses one common arc partition on the two compressed experiments. -/
theorem arc_physical {h a b : ℕ} [Nonempty (Fin h)] {U : Fin h → Sq (Fin a)}
    {V : Fin h → Sq (Fin b)} (hu : ∀ i, IsQuantumState (U i)) (su : SameRange U)
    (hv : ∀ i, IsQuantumState (V i)) (sv : SameRange V) :
    ∃ X Y : States (Fin h),
      Exact U X.val.val.val ∧ Exact X.val.val.val U ∧
      Exact V Y.val.val.val ∧ Exact Y.val.val.val V ∧
      (∀ i, Fintype.card X.val.val.D = (U i).rank) ∧
      (∀ i, Fintype.card Y.val.val.D = (V i).rank) ∧
      asymptoticRateOf (plainBlocks U V) = arcInf X Y ∧
      (∀ R : ℝ, 0 ≤ R → (ENNReal.ofReal R ≤ asymptoticRateOf (plainBlocks U V) ↔
        cutoff X Y R)) ∧
      ((∃ t : ℝ, 1 < t ∧ cutoff X Y t) ↔ StrictGain U V) ∧
      ((∃ t : ℝ, 1 < t ∧ cutoff X Y t) → EqualBlocks U V ∧ CommonReturn U V) ∧
      (EqualBlocks U V ∨ CommonReturn U V → cutoff X Y 1) ∧
      ∀ j : Fin h,
        (cutoff X Y 1 ↔ NearbyBlocks V j (EqualBlocks U)) ∧
        (cutoff X Y 1 ↔ NearbyBlocks V j (CommonReturn U)) ∧
        (cutoff X Y 1 ↔ NearbyBlocks V j (fun Z => EqualBlocks U Z ∧ CommonReturn U Z)) := by
  obtain ⟨X,ux,xu,dx⟩ := realize hu su
  obtain ⟨Y,vy,yv,dy⟩ := realize hv sv
  have e := mean_plain_rebase ux xu vy yv
  have w : cutoff X Y 1 ↔ AtLeastOne U V :=
    (probe_weak X Y).trans (row_plain_threshold ux xu vy yv 1).symm
  have s : (∃ t : ℝ, 1 < t ∧ cutoff X Y t) ↔ StrictGain U V := by
    rw [probe_strict]
    unfold StrictGain
    rw [e]
  obtain ⟨r,k⟩ := common_range_bounds hu su hv sv (Classical.arbitrary (Fin h))
  refine ⟨X,Y,ux,xu,vy,yv,dx,dy,?_,?_,s,fun t => r (s.mp t),fun t => w.mpr (k t),?_⟩
  · rw [e]
    exact probe_rate X Y
  · intro R hr
    rw [e]
    exact probe_criterion hr
  · intro j
    obtain ⟨_,p,q,g⟩ := common_range_criterion hu su hv sv j
    exact ⟨w.trans p,w.trans q,w.trans g⟩

end PacketSystems
