import PhaseRateSquare
import PhaseRateLimit
import ArcOptimum

noncomputable section
namespace ArcRates
open ArcForms SlopeForms JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

theorem void_phase_iff (no : ¬ HasMeet Z) {R : ℝ} :
    PhaseBound hz hy R ↔ SquareRate Z B R := by
  refine ⟨fun p => p.1,fun sq => ?_⟩
  obtain ⟨u⟩ := charts_exist Z
  obtain ⟨v⟩ := charts_exist B
  exact ⟨sq,u,v,fun n => (not_nonempty_iff.mpr (void_chart no u) n).elim⟩

theorem void_necessary (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (no : ¬ HasMeet Z) : PhaseNecessary hz hy := by
  intro n m hn h
  exact (void_phase_iff hz hy no).mpr (square_necessary hz hy hnz hny ⟨n,m,hn,h,rfl⟩)

theorem void_ratios (no : ¬ HasMeet Z) (u : Charts Z) (v : Charts B) :
    ArcOrder.allRatios u v hz hy = squareValues Z B := by
  ext x
  constructor
  · rintro (e|⟨n,_⟩)
    · exact e
    · exact (not_nonempty_iff.mpr (void_chart no u) n).elim
  · exact fun h => Or.inl h

end ArcRates
#print axioms ArcRates.void_phase_iff
#print axioms ArcRates.void_necessary
#print axioms ArcRates.void_ratios