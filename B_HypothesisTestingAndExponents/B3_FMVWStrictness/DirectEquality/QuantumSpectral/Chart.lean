import QuantumSpectral.CrossLaw

/-! A rank-one corner and a ball in the off-diagonal column. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

structure Corner (P : Space (m+1)) : Prop where
  star : Pᴴ = P
  idem : P * P = P
  tr : P.trace = 1

def columnBall (P : Space (m+1)) : Set (Space (m+1)) :=
  {Z | P * Z = 0 ∧ Z * P = Z ∧ Z * Zᴴ ≤ 1-P}

def slope (m : ℕ) : ℝ := (4 * (m:ℝ))⁻¹

def chartAlt (P Z : Space (m+1)) : Space (m+1) :=
  (1/4 : ℝ) • P + (slope m / 2) • (Z + Zᴴ) + (3 * slope m) • (1-P)

def chartNull (P W : Space (m+1)) : Space (m+1) :=
  (1/2 : ℝ) • P + slope m • (W + Wᴴ) + (2 * slope m) • (1-P)

end QuantumSpectral
