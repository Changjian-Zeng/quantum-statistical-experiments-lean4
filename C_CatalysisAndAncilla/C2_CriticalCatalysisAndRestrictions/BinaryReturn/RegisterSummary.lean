import RegisterContinuity
import RegisterFamily

noncomputable section
namespace FlagDecision
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagCriteria
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem restricted (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) :
    Tests X Y U V ∧ Cases X Y U V ∧ Sufficient X Y U V := by
  exact ⟨tests_of_states hx hy tx ty hu hv tu tv,cases_of_states hx hy tx ty hu hv tu tv,
    continuous_tests hx hy tx ty hu hv tu tv⟩

theorem separation :
    Stable ∧ Activated ∧ Fibers ∧
      ∀ k : ℕ, 2 ≤ k → FamilyResult k :=
  ⟨stable_return,activated_return,fibers_return,common_family⟩

theorem combined (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) :
    (HasPureReturn X Y U V ↔ PointTest X Y U V) ∧
    (Extended (Pure X Y) U V ↔ Approximate (fun T => PointTest X Y T V) U) ∧
    (¬ Extended (Pure X Y) U V ↔ Excluded X Y U V) ∧
    (Nested X Y → (HasClassicalReturn X Y U V ↔ PointTest X Y U V)) ∧
    Stable ∧ Activated ∧ Fibers ∧ (∀ k : ℕ, 2 ≤ k → FamilyResult k) := by
  obtain ⟨a,b,_⟩ := restricted hx hy tx ty hu hv tu tv
  exact ⟨a.1,a.2.1,b.2.2.1,a.2.2.1,separation⟩

end FlagDecision
