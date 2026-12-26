import QuantumSynergy.ExactLDLCore
import QuantumSynergy.SquareCode

/-! A rational Gram matrix can be factored using only rational arithmetic
and finite searches for four squares of natural numbers. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix

/-- The algorithm is total. Its reconstruction guarantee assumes positive
definiteness of the given matrix after scalar extension. -/
def frameCode {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin (4*n)) (Fin n) ℚ :=
  ExactFactors.compute squareCode G

theorem frameCode_correct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (hp : IsPD (G.map (fun x => (x : ℂ)))) :
    (frameCode G).transpose * frameCode G = G :=
  ExactFactors.compute_correct squareCode squareCode_correct G hp

end QuantumSynergy
