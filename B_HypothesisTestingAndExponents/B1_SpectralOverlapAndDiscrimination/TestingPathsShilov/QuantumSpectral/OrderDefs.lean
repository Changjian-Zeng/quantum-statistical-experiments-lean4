import QuantumSpectral.Window
import Mathlib.Data.EReal.Operations
import Mathlib.Order.LiminfLimsup

noncomputable section
namespace QuantumSpectral
open Filter

def expo (n : ℕ) (z : ℝ) : EReal :=
  if z ≤ 0 then ⊤ else ((-Real.log z / (n : ℝ) : ℝ) : EReal)

def level (o : Bool) (f : ℕ → EReal) : EReal :=
  if o then limsup f atTop else liminf f atTop

def worst {I : Type} [Fintype I] [Nonempty I] (a : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty a

def bottleneck {I : Type} (n : ℕ) (x y : I → ℝ) (q : ℝ) : EReal :=
  ⨅ i, ⨅ (_ : expo n (y i) ≤ (q : EReal)), expo n (x i)

end QuantumSpectral
