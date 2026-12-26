import Renyi

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

abbrev Bit := Fin 2

def two (x y : ℝ) : Sq Bit := realDiag ![x,y]
def turn (h : ℝ) : Sq Bit :=
  !![((Real.sqrt (1-h) : ℝ) : ℂ), (Real.sqrt h : ℂ);
     (Real.sqrt h : ℂ), -(Real.sqrt (1-h) : ℂ)]
def tilt (x y h : ℝ) : Sq Bit := turn h * two x y * (turn h)ᴴ
def noise : ℝ := 1/256
def rare : ℝ := noise^2
def freq : ℝ := 1-rare
def rightR := tilt freq rare noise
def rightS := two freq rare

#print axioms QCert.Bit

end QCert

#print axioms QCert.two
#print axioms QCert.turn
#print axioms QCert.tilt
#print axioms QCert.noise
#print axioms QCert.rare
#print axioms QCert.freq
#print axioms QCert.rightR
#print axioms QCert.rightS
