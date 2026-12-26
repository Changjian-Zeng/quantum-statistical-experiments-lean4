import QuantumSpectral.MeetShortData

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

def shortDiag (x y : ℝ) : Space 4 := diagonal ![(x:ℂ),(y:ℂ),0,0]

def shortU (h : ℝ) : ℝ := ((20/33 : ℝ)^(-h) + (5/33 : ℝ)^(-h))/2

def shortV (h : ℝ) : ℝ := (8/33 : ℝ)^(-h)

theorem shortU_pos (h : ℝ) : 0 < shortU h := by
  unfold shortU
  positivity

theorem shortV_pos (h : ℝ) : 0 < shortV h := by
  unfold shortV
  positivity

theorem shortDiag_mul (x y z w : ℝ) :
    shortDiag x y * shortDiag z w = shortDiag (x*z) (y*w) := by
  unfold shortDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

theorem shortDiag_adj (x y : ℝ) : (shortDiag x y)ᴴ = shortDiag x y := by
  unfold shortDiag
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

theorem shortJ_diag : shortJ = shortDiag 1 1 := by simp [shortJ,shortDiag]

theorem shortDiag_smul (r x y : ℝ) : r • shortDiag x y = shortDiag (r*x) (r*y) := by
  unfold shortDiag
  rw [← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> simp [Complex.real_smul]

end QuantumSpectral

#print axioms QuantumSpectral.shortDiag
#print axioms QuantumSpectral.shortU
#print axioms QuantumSpectral.shortV
#print axioms QuantumSpectral.shortU_pos
#print axioms QuantumSpectral.shortV_pos
#print axioms QuantumSpectral.shortDiag_mul
#print axioms QuantumSpectral.shortDiag_adj
#print axioms QuantumSpectral.shortJ_diag
#print axioms QuantumSpectral.shortDiag_smul
