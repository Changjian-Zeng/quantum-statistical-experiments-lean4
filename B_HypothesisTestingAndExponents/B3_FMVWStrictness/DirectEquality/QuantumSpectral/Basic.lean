import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

abbrev Mat (ι : Type) := Matrix ι ι ℂ
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Eff (T : Mat ι) : Prop := T.PosSemidef ∧ (1-T).PosSemidef
def Proj (P : Mat ι) : Prop := Pᴴ = P ∧ P * P = P
def sq (Y : Mat ι) : ℝ := (Yᴴ * Y).trace.re
def err (s : Bool) (T Y : Mat ι) : ℝ :=
  (Yᴴ * (if s then 1-T else T) * Y).trace.re
def step (s : Bool) (P T : Mat ι) : Mat ι :=
  (if s then P else 0) + (1-P) * T * (1-P)
def cost {α β : Type} [Fintype α] [Fintype β] (a : α → ℝ) (b : β → ℝ)
    (P : α → Mat ι) (Q : β → Mat ι) : ℝ :=
  ∑ i, ∑ j, min (a i) (b j) * (P i * Q j).trace.re

end QuantumSpectral
