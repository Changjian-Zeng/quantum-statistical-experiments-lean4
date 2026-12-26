import QuantumSpectral.MeetProjectionRank

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


def shortP : Space 4 :=
  !![25/66, 0, 15/66, 0;
      0, 8/33, 0, 0;
      15/66, 0, 25/66, 0;
      0, 0, 0, 0]

def shortQ : Space 4 :=
  !![8/33, 0, 0, 0;
      0, 25/66, 0, 15/66;
      0, 0, 0, 0;
      0, 15/66, 0, 25/66]

def shortJ : Space 4 := diagonal ![1,1,0,0]

def shortRho : Space 4 := (1/2 : ℝ) • shortJ

def shortCommon : Space 4 := (8/33 : ℝ) • shortJ

def shortA : Space 4 :=
  !![1, 0, -3/5, 0;
      0, 1, 0, -3/5;
      0, 0, 0, 0;
      0, 0, 0, 0]

end QuantumSpectral

#print axioms QuantumSpectral.shortP
#print axioms QuantumSpectral.shortQ
#print axioms QuantumSpectral.shortJ
#print axioms QuantumSpectral.shortRho
#print axioms QuantumSpectral.shortCommon
#print axioms QuantumSpectral.shortA
