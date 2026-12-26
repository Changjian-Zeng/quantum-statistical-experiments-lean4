import FlagDecision
import BinaryInstrument

noncomputable section
namespace BinaryReturn
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers FlagCriteria
open AngleAssembly SlopeSufficiency
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- The equivalences use the original target in the weak tests and the
strictly mixed target for the physical return. -/
theorem all_supports (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Pure X Y) U V ↔ Criterion X Y U V) ∧
    (Criterion X Y U V ↔ WitnessTest X Y U V) ∧
    (Criterion X Y U V ↔ ColumnTest X Y U V) ∧
    (Criterion X Y U V ↔ AngleTest X Y U V) ∧
    (Criterion X Y U V ↔ Approximate (fun W => HasPureReturn X Y W V) U) ∧
    (Criterion X Y U V ↔ FlagMixture.Path X Y U V) ∧
    (Criterion X Y U V ↔ OrderedTests X Y U V) ∧
    (Criterion X Y U V ↔ Physical X Y U V) := by
  obtain ⟨a,b,c,d⟩ := support_iff hx hy tx ty hu hv tu tv
  have w := a.symm.trans (path_iff hx hy tx ty hu hv tu tv)
  obtain ⟨t,q⟩ := path_tests hx hy tx ty tu tv
  exact ⟨a,a.symm.trans b,a.symm.trans c,a.symm.trans d,a.symm.trans (pure_iff hu tu),
    w,w.trans q,(w.trans t).trans physical_tables⟩

theorem by_support (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (X = Y → (Criterion X Y U V ↔ U = V)) ∧
    (Nested X Y →
      (Criterion X Y U V ↔ EverySlope X Y U V) ∧
      (Criterion X Y U V ↔ ExactMixtures X Y U V)) ∧
    (¬ Nested X Y →
      (Criterion X Y U V ↔ AdmissibleComparison X Y U V) ∧
      (Criterion X Y U V ↔ AdmissibleTests X Y U V) ∧
      (Criterion X Y U V ↔ Relative X Y U V) ∧
      (Criterion X Y U V ↔ LocalTests X Y U V)) := by
  have a := (physical_iff hx hy tx ty hu hv tu tv).symm
  refine ⟨?_,fun e => ?_,fun e => ?_⟩
  · rintro rfl
    exact a.trans (FlagConstant.constant_iff hx tx hu hv tu tv).1
  · obtain ⟨r,_,_,b,_⟩ := nested_tests hx hy tx ty hu hv tu tv e
    exact ⟨a.trans r,a.trans b⟩
  obtain ⟨r,b,c,d,_⟩ := crossing_tests hx hy tx ty hu hv tu tv e
  exact ⟨a.trans r,a.trans b,a.trans c,a.trans d⟩

#print axioms classical_tests
#print axioms nested_tests
#print axioms crossing_tests
#print axioms crossing_comparison
#print axioms crossing_witness
#print axioms physical_iff
#print axioms path_iff
#print axioms physical_path
#print axioms realize_at_accuracy
#print axioms all_supports
#print axioms by_support

theorem restricted_experiments (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Pure X Y) U V ↔ Criterion X Y U V) ∧
    (Criterion X Y U V ↔ Physical X Y U V) ∧
    (Nested X Y → (Criterion X Y U V ↔ EverySlope X Y U V)) ∧
    (¬ Nested X Y → (Criterion X Y U V ↔ AdmissibleComparison X Y U V)) ∧
    FlagCriteria.Stable ∧ FlagCriteria.Activated ∧ FlagCriteria.Fibers ∧
    (∀ k : ℕ, 2 ≤ k → FlagDecision.FamilyResult k) := by
  obtain ⟨_,a,b⟩ := by_support hx hy tx ty hu hv tu tv
  exact ⟨physical_iff hx hy tx ty hu hv tu tv,physical_path hx hy tx ty hu hv tu tv,
    fun h => (a h).1,fun h => (b h).1,FlagDecision.separation⟩

#print axioms restricted_experiments

end BinaryReturn
