import QuantumCommon.PairedBranch

/-! Four two-dimensional subspaces arranged on the edges of a tetrahedron. -/
noncomputable section
namespace QuantumCommon
open Matrix

def loopFlip : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

def loopSign : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

def loopU (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then loopFlip
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then loopSign
  else 1

/-- Edge order 01, 02, 03, 12, 13, 23. -/
def loopEdge : Fin 4 → Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1,1,1,0,0,0], ![1,0,0,1,1,0], ![0,1,0,loopFlip,0,1], ![0,0,1,0,loopSign,1]]

def loopV (i : Fin 4) : Matrix (Fin 12) (Fin 2) ℂ :=
  Matrix.of fun t j =>
    let e := (finProdFinEquiv (m := 6) (n := 2)).symm t
    loopEdge i e.1 e.2 j

def loopX (i : Fin 4) : Matrix (Fin 12) (Fin 12) ℂ :=
  (6:ℂ)⁻¹ • (loopV i * (loopV i)ᴴ)

def loopStack : Matrix (Fin 12) (Fin 4 × Fin 2) ℂ :=
  Matrix.of fun t z => loopV z.1 t z.2

end QuantumCommon
