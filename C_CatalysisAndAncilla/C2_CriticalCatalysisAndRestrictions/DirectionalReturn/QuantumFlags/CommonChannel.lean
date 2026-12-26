import QuantumFlags.ChannelExclusion

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]

def CommonChannel (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∃ (R : Type) (_inst : Fintype R) (K : R → Matrix O I ℂ),
    (∑ r, (K r)ᴴ * K r = 1) ∧
    (∑ r, K r * X * (K r)ᴴ) = U ∧ (∑ r, K r * Y * (K r)ᴴ) = V

def wordMatrix (n : ℕ) (X : Matrix I I ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun i j => ∏ t, X (i t) (j t)

def wordLaw (n : ℕ) (a : I → ℝ) (i : Fin n → I) : ℝ := ∏ t, a (i t)

def jointLaw (a : I → ℝ) (b : O → ℝ) (z : I × O) : ℝ := a z.1 * b z.2

end QuantumFlags
