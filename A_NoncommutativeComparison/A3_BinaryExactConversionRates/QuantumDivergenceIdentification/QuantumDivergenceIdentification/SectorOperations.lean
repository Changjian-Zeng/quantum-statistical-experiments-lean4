import QuantumDivergenceIdentification.SectorIdentification
import QuantumDivergenceIdentification.ReadingComparison
import QuantumDivergenceIdentification.Perturbation

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped ENNReal Kronecker MatrixOrder ComplexOrder
open ArcRates WordFixed
set_option maxHeartbeats 900000

open PinnedRates

variable {u : Rows} {P : Set (Rows → ℝ)}

def shiftedTarget (y : Rows) (d : NestCompact.D) : Rows :=
  ⟨y.D,mixedTarget (y.val 0) (y.val 1) d.val,
    mixed_state (y.state 0) (y.state 1) d.property⟩

/-- The target may be outside the reference sector. Each shifted target
must be reachable and pass all strict tests in the specified closure. -/
def shiftTests (u : Rows) (P : Set (Rows → ℝ)) (y : Rows) : Prop :=
  ∀ d : NestCompact.D, ∃ h : profile u ≤ profile (shiftedTarget y d),
    ∀ k : readingSpace u P, k.val ⟨shiftedTarget y d,h⟩ < 1

theorem reading_strict (a : Tests (sectorSystem u) (observed u P)) (y : Rows) :
    1 < tableQuantumValue u.state y.state ↔
      ∃ h : profile u ≤ profile y, ∀ k : readingSpace u P, k.val ⟨y,h⟩ < 1 := by
  constructor
  · intro b
    have h : profile u ≤ profile y := by
      apply (profile_moves _ _).mp
      by_contra no
      have z := (table_physical u.state y.state).1.symm.trans (pair_failed u.state y.state no).2.1
      exact b.not_ge (z.trans_le zero_le_one)
    exact ⟨h,(reading_comparison u a ⟨y,h⟩).1.mpr b⟩
  rintro ⟨h,b⟩
  exact (reading_comparison u a ⟨y,h⟩).1.mp b

theorem reading_perturbation (a : Tests (sectorSystem u) (observed u P)) (y : Rows) :
    (Perturb y.val (fun _ _ _ z => Large u.val z) ↔ shiftTests u P y) ∧
    (Perturb y.val (fun _ _ _ z => Catalytic u.val z) ↔ shiftTests u P y) := by
  obtain ⟨w,h,_⟩ := perturbation u.state y.state
  have e : Perturb y.val (fun _ _ _ z => Large u.val z) ↔ shiftTests u P y :=
    h.trans (forall_congr' fun d => reading_strict a (shiftedTarget y d))
  exact ⟨e,w.symm.trans e⟩

structure SectorResult (u : Rows) (P : Set (Rows → ℝ)) : Prop extends Identified u P where
  exactComparison : ∀ y : Sector u,
    ((∀ k : readingSpace u P, k.val y < 1) ↔ 1 < tableQuantumValue u.state y.val.state) ∧
    ((∀ k : readingSpace u P, k.val y < 1) → Large u.val y.val.val ∧ Catalytic u.val y.val.val) ∧
    (Large u.val y.val.val ∨ Catalytic u.val y.val.val → ∀ k : readingSpace u P, k.val y ≤ 1)
  excluded : ∀ y : Rows, ¬ profile u ≤ profile y → ¬ Large u.val y.val ∧ ¬ Catalytic u.val y.val
  approximateComparison : ∀ y : Rows,
    (Perturb y.val (fun _ _ _ z => Large u.val z) ↔ shiftTests u P y) ∧
    (Perturb y.val (fun _ _ _ z => Catalytic u.val z) ↔ shiftTests u P y)

theorem sector_result (h : SectorInput u P) : SectorResult u P :=
  ⟨sector_identification h,reading_comparison u (sector_tests h),
    fun y no => outside u.state y.state (fun e => no ((profile_moves u y).mp e)),
    reading_perturbation (sector_tests h)⟩

theorem square_result (u : Rows) (sh : shape (profile u) = .N) :
    SectorResult u squareFamily := sector_result (square_input u sh)

end QuantumDivergenceIdentification
