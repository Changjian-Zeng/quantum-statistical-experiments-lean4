import ScaleRate
import CommonRanges

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon RowCompare
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000
variable {L : Type} {X Y : States L}

open scoped ENNReal
open CatalystCenterPetz (asymptoticRateOf)

def Weak (X Y : States L) : Prop := Respects X Y ∧ ∀ f : tested X, f.val Y ≤ 1
def Strong (X Y : States L) : Prop := Respects X Y ∧ ∀ f : tested X, f.val Y < 1

def value (X Y : States L) : ℝ≥0∞ := by
  classical
  exact if Respects X Y then ⨅ f : tested X, (ENNReal.ofReal (f.val Y))⁻¹ else 0

theorem value_eq [Fintype L] (X Y : States L) : rate X Y = value X Y := by
  unfold value
  split
  · exact rate_formula ‹_›
  · exact incompatible_rate ‹_›

theorem weak_criterion [Fintype L] (X Y : States L) :
    AtLeastOne X.val.val.val Y.val.val.val ↔ Weak X Y := by
  by_cases h : Respects X Y
  · exact (finite_threshold h).trans ⟨fun p => ⟨h,p⟩,fun p => p.2⟩
  · have ub : (0 : ℝ) ∈ upperBounds (ratios X Y) :=
      (rate_upper le_rfl).mp (by rw [incompatible_rate h,ENNReal.ofReal_zero])
    exact ⟨fun g => (one_pos.not_ge (g _ ub)).elim,fun g => (h g.1).elim⟩

theorem strong_criterion [Fintype L] (X Y : States L) :
    StrictGain X.val.val.val Y.val.val.val ↔ Strong X Y := by
  constructor
  · intro g
    have h : Respects X Y := by
      obtain ⟨_,_,p,q,k⟩ := g
      exact respect_of_block (p.trans q) k
    exact ⟨h,(finite_strict h).mp g⟩
  · exact fun g => (finite_strict g.1).mpr g.2

theorem realize {I : Type} [Fintype I] [DecidableEq I] [Nonempty L]
    {U : L → Sq I} (hu : ∀ i, IsQuantumState (U i)) (s : SameRange U) :
    ∃ X : States L, Exact U X.val.val.val ∧ Exact X.val.val.val U ∧
      (∀ i, Fintype.card X.val.val.D = (U i).rank) := by
  obtain ⟨c,A,ha,ua,au,pc,d,_⟩ := row_support_dimension hu s
  let P : Packet L := { D := Fin c, val := A, hp := fun i => (ha i).1 }
  let V : States L := ⟨⟨P,show Nonempty (Fin c) from ⟨⟨0,pc⟩⟩⟩,fun i => (ha i).2⟩
  exact ⟨V,ua,au,fun i => (Fintype.card_fin c).trans (d i)⟩

theorem physical_criteria {h a b : ℕ} {U : Fin h → Sq (Fin a)} {V : Fin h → Sq (Fin b)}
    (hu : ∀ i, IsQuantumState (U i)) (su : SameRange U)
    (hv : ∀ i, IsQuantumState (V i)) (sv : SameRange V) (j : Fin h) :
    ∃ X Y : States (Fin h),
      Exact U X.val.val.val ∧ Exact X.val.val.val U ∧
      Exact V Y.val.val.val ∧ Exact Y.val.val.val V ∧
      asymptoticRateOf (plainBlocks U V) = value X Y ∧
      (Weak X Y ↔ NearbyBlocks V j (EqualBlocks U)) ∧
      (Weak X Y ↔ NearbyBlocks V j (CommonReturn U)) ∧
      (Weak X Y ↔ NearbyBlocks V j (fun Z => EqualBlocks U Z ∧ CommonReturn U Z)) ∧
      (Strong X Y ↔ StrictGain U V) ∧
      (Strong X Y → EqualBlocks U V ∧ CommonReturn U V) ∧
      (EqualBlocks U V ∨ CommonReturn U V → Weak X Y) := by
  let : Nonempty (Fin h) := ⟨j⟩
  obtain ⟨X,ux,xu,_⟩ := realize hu su
  obtain ⟨Y,vy,yv,_⟩ := realize hv sv
  have e := mean_plain_rebase ux xu vy yv
  have w : Weak X Y ↔ AtLeastOne U V :=
    (weak_criterion X Y).symm.trans (row_plain_threshold ux xu vy yv 1).symm
  have s : Strong X Y ↔ StrictGain U V := by
    rw [← strong_criterion]
    unfold StrictGain
    rw [e]
  obtain ⟨_,p,q,g⟩ := common_range_criterion hu su hv sv j
  obtain ⟨r,k⟩ := common_range_bounds hu su hv sv j
  exact ⟨X,Y,ux,xu,vy,yv,by rw [e]; exact value_eq X Y,
    w.trans p,w.trans q,w.trans g,s,fun t => r (s.mp t),fun t => w.mpr (k t)⟩
end PacketSystems
