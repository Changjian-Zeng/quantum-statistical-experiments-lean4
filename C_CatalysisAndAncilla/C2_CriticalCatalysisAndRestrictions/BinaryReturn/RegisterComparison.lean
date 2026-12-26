import PointValues
import PowerEquivalence
import RegisterCases

noncomputable section
namespace FlagDecision
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagCriteria FlagPowers FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def Tests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  (HasPureReturn X Y U V ↔ PointTest X Y U V) ∧
  (Extended (Pure X Y) U V ↔ Approximate (fun T => PointTest X Y T V) U) ∧
  (Nested X Y → (HasClassicalReturn X Y U V ↔ PointTest X Y U V)) ∧
  (¬ Nested X Y →
    (Extended (Pure X Y) U V ↔ ∀ d : ℝ, 0 < d → d < 1 → PointTest X Y (blend d U V) V) ∧
    (AdmissibleTests X Y U V ↔ AdmissibleComparison X Y U V) ∧
    (Extended (Pure X Y) U V → AdmissibleComparison X Y U V))

theorem tests_of_states (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) : Tests X Y U V := by
  have r := cases_of_states hx hy tx ty hu hv tu tv
  have eq : (fun T => FlagOrder.Criterion X Y T V) = (fun T => PointTest X Y T V) :=
    funext fun _ => propext point_iff
  refine ⟨r.1.trans point_iff,?_,fun n => (FlagOrder.nested hx hy n tx ty tu tv).trans point_iff,?_⟩
  · rw [r.2.1,Accepted,eq]
  intro n
  refine ⟨?_,admissible_iff hx hy n tx ty hu hv tu tv,fun p =>
    (admissible_of_return hx hy n tx ty hu hv tu tv p).2⟩
  rw [FlagOrder.path hx hy (cross_pair n).1 tx ty hu hv tu tv]
  exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ => point_iff

theorem exact_separation (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    ¬ HasPureReturn X Y U V ↔
      ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℝ D) (Q : Set D), FlagOrder.Complete Q ∧
        ∃ F G : Scores O D, ∀ t : FlagOrder.Trial I O,
          FlagOrder.Small t → difference X Y U V F G t ∈ Q := by
  classical
  rw [(FlagOrder.exact_return hx hy tx ty tu tv).trans point_iff]
  unfold PointTest
  push Not
  rfl

end FlagDecision
