import BinaryBranches
import PointValues

noncomputable section
namespace BinaryReturn
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers FlagCriteria
open AngleAssembly SlopeSufficiency
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

open scoped Classical
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- Use the system-only slope test on nested supports and otherwise
the single-start qubit test with the admissible exponents. -/
def Criterion (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  if Nested X Y then EverySlope X Y U V else AdmissibleComparison X Y U V

def WitnessTest (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  if Nested X Y then EverySlope X Y U V else AdmissibleTests X Y U V

def ColumnTest (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  if Nested X Y then EverySlope X Y U V else Relative X Y U V

def AngleTest (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  if Nested X Y then EverySlope X Y U V else LocalTests X Y U V

theorem support_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Pure X Y) U V ↔ Criterion X Y U V) ∧
    (Extended (Pure X Y) U V ↔ WitnessTest X Y U V) ∧
    (Extended (Pure X Y) U V ↔ ColumnTest X Y U V) ∧
    (Extended (Pure X Y) U V ↔ AngleTest X Y U V) := by
  by_cases e : Nested X Y
  · have w := nested_iff_weak hx hy tx ty hu hv tu tv e
    simp only [Criterion,WitnessTest,ColumnTest,AngleTest,ite_eq_left e]
    exact ⟨w,w,w,w⟩
  have t := crossing_tests hx hy tx ty hu hv tu tv e
  simp only [Criterion,WitnessTest,ColumnTest,AngleTest,ite_eq_right e]
  exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩

theorem physical_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Criterion X Y U V :=
  (support_iff hx hy tx ty hu hv tu tv).1

theorem path_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ FlagMixture.Path X Y U V := by
  refine ⟨?_,extended_of_path hu hv tu tv⟩
  intro h
  by_cases e : Nested X Y
  · have b := (nested_tests hx hy tx ty hu hv tu tv e).2.2.2.1.mp h
    exact fun d q t => classical_to_pure _ _ _ _ (b d q t)
  exact assemble_path hx hy tx ty hu hv tu tv e ((crossing_test hx hy tx ty hu hv tu tv e).1.mp h)

/-- One finite table, hence one pair of auxiliary states and one channel,
for each specified mixed target. -/
def Tables (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → Nonempty (Table X Y (blend d U V) V)

def OrderedTests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → FlagDecision.PointTest X Y (blend d U V) V

theorem path_tests (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    (FlagMixture.Path X Y U V ↔ Tables X Y U V) ∧
    (FlagMixture.Path X Y U V ↔ OrderedTests X Y U V) := by
  constructor
  · exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ =>
      table_iff hx hy tx ty (blend_trace tu tv d) tv
  exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ =>
    (FlagOrder.exact_return hx hy tx ty (blend_trace tu tv d) tv).trans FlagDecision.point_iff

theorem path_of_criterion (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Criterion X Y U V) : FlagMixture.Path X Y U V :=
  (path_iff hx hy tx ty hu hv tu tv).mp ((physical_iff hx hy tx ty hu hv tu tv).mpr h)

theorem criterion_of_path (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : FlagMixture.Path X Y U V) : Criterion X Y U V :=
  (physical_iff hx hy tx ty hu hv tu tv).mp (extended_of_path hu hv tu tv h)

theorem table_of_criterion (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Criterion X Y U V) (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
    Nonempty (Table X Y (blend d U V) V) :=
  (path_tests hx hy tx ty tu tv).1.mp (path_of_criterion hx hy tx ty hu hv tu tv h) d hd hd'

end BinaryReturn
