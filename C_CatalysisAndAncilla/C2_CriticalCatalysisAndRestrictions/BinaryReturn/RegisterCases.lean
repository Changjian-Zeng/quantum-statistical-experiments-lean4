import FlagOrder
import FlagPowers
import FlagSplice

noncomputable section
namespace FlagDecision
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagCriteria FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def Accepted (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  Approximate (fun T => FlagOrder.Criterion X Y T V) U

def Excluded (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ T : Matrix O O ℂ, T.PosSemidef → T.trace = 1 →
    (CFC.abs (T-U)).trace.re / 2 ≤ δ →
    ∃ Q : Set (FlagOrder.Values O), FlagOrder.Complete Q ∧
      ∀ t : FlagOrder.Trial I O, FlagOrder.Small t → FlagOrder.test X Y T V t ∈ Q

theorem alternatives : ¬ Accepted X Y U V ↔ Excluded X Y U V := by
  classical
  unfold Excluded Accepted Approximate FlagOrder.Criterion
  push Not
  rfl

def Crossing (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  (∀ d : ℝ, 0 < d → d < 1 → ∀ s, Nonempty (Local X Y (blend d U V) V s)) ∧
  FlagPowers.Comparison X Y U V ∧ FlagPowers.NoWitness X Y U V

def Cases (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  (HasPureReturn X Y U V ↔ FlagOrder.Criterion X Y U V) ∧
  (Extended (Pure X Y) U V ↔ Accepted X Y U V) ∧
  (¬ Extended (Pure X Y) U V ↔ Excluded X Y U V) ∧
  (X = Y → (Accepted X Y U V ↔ U = V)) ∧
  (Nested X Y →
    (HasClassicalReturn X Y U V ↔ FlagOrder.Criterion X Y U V) ∧
    (Accepted X Y U V ↔ Extended (Sparse X Y) U V) ∧
    (Accepted X Y U V ↔ Approximate (fun T => HasClassicalReturn X Y T V) U) ∧
    (Accepted X Y U V → Conditions X Y U V)) ∧
  (¬ Nested X Y →
    (Accepted X Y U V ↔ ∀ d : ℝ, 0 < d → d < 1 → FlagOrder.Criterion X Y (blend d U V) V) ∧
    (Accepted X Y U V → Crossing X Y U V))

theorem cases_of_states (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) : Cases X Y U V := by
  have a : Extended (Pure X Y) U V ↔ Accepted X Y U V :=
    FlagOrder.all_supports hx hy tx ty hu tu tv
  refine ⟨FlagOrder.exact_return hx hy tx ty tu tv,a,a.not.trans alternatives,?_,?_,?_⟩
  · rintro rfl
    exact a.symm.trans (FlagConstant.constant_iff hx tx hu hv tu tv).1
  · intro n
    obtain ⟨b,c,f⟩ := nested_conditions hx hy hu n tx ty tu tv
    exact ⟨FlagOrder.nested hx hy n tx ty tu tv,a.symm.trans b,a.symm.trans c,fun p => f (a.mpr p)⟩
  intro n
  refine ⟨a.symm.trans (FlagOrder.path hx hy (FlagPowers.cross_pair n).1 tx ty hu hv tu tv),?_⟩
  intro ok
  have b := a.mpr ok
  exact ⟨crossing_trials hx hy n tx ty hu hv tu tv b,FlagPowers.necessary hx hy n tx ty hu hv tu tv b⟩

end FlagDecision
