import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pulseWord (X : ℝ → Matrix ι ι ℂ) : List (ℝ × Bool) → Matrix ι ι ℂ
  | [] => 1
  | (t,b) :: w => (if b then (X t)ᴴ else X t) * pulseWord X w

end QuantumCommon
