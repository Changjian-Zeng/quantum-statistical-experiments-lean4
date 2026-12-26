import QuantumSpectral.Recurrence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

noncomputable section
namespace QuantumSpectral
open Set

def atomValue (t x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then Real.exp (t * Real.log x + (1-t) * Real.log y) else 0

def moment {I : Type} [Fintype I] (x y : I → ℝ) (t : ℝ) :=
  ∑ i, atomValue t (x i) (y i)

def potential (K a b : ℝ) :=
  sInf ((fun t : ℝ => t*a + (1-t)*b + K*(t^2-1)) '' Icc (0:ℝ) 1)

end QuantumSpectral
