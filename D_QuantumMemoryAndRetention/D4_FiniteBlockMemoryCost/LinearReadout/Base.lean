import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker ComplexConjugate
namespace QCert

abbrev I3 := Fin 3
abbrev I9 := I3 × I3
abbrev Sq (I : Type) := Matrix I I ℂ

def D : Sq I3 := !![1,0,0;0,2,0;0,0,3]
def B : Sq I3 := !![2,1,-Complex.I;1,2,1;Complex.I,1,2]
def R : Sq I3 := (6:ℂ)⁻¹ • D
def S : Sq I3 := (6:ℂ)⁻¹ • B

def XR : Sq I9 := R ⊗ₖ Rᵀ
def XS : Sq I9 := S ⊗ₖ Sᵀ
def YR : Sq I9 := Rᵀ ⊗ₖ Rᵀ
def YS : Sq I9 := Sᵀ ⊗ₖ Sᵀ

def HX : Sq I9 := D ⊗ₖ Dᵀ - (8:ℂ) • (B ⊗ₖ Bᵀ)
def HY : Sq I9 := Dᵀ ⊗ₖ Dᵀ - (8:ℂ) • (Bᵀ ⊗ₖ Bᵀ)
end QCert
#print axioms QCert.I3
#print axioms QCert.I9
#print axioms QCert.Sq
#print axioms QCert.D
#print axioms QCert.B
#print axioms QCert.R
#print axioms QCert.S
#print axioms QCert.XR
#print axioms QCert.XS
#print axioms QCert.YR
#print axioms QCert.YS
#print axioms QCert.HX
#print axioms QCert.HY
