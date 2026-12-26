import RegisterComparison
import FlagPatch

noncomputable section
namespace FlagDecision
open Matrix QuantumFlags FlagSlopes FlagCriteria FlagSplice FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1700000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def RealTests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  ∀ s : ℝ, WeakAt X Y U V V s

def Sufficient (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :=
  (X ≠ Y → LatticeRows X Y U V → PointTest X Y U V) ∧
  (X ≠ Y → LatticePath X Y U V → Extended (ClassicalPair X Y) U V ∧
    Accepted X Y U V ∧ RealTests X Y U V)

theorem continuous_tests (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) : Sufficient X Y U V := by
  constructor
  · intro ne p
    exact (tests_of_states hx hy tx ty hu hv tu tv).1.mp
      (classical_to_pure _ _ _ _ (lattice_return hx hy ne tx ty tu tv hv p))
  intro ne p
  obtain ⟨_,a,b,c⟩ := path_return hx hy ne tx ty hu hv tu tv p
  exact ⟨a,(cases_of_states hx hy tx ty hu hv tu tv).2.1.mp b,c⟩

end FlagDecision
