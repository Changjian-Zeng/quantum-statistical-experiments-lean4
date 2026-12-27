import LpiBridgeSymm
import LpiChoose
import LpiPlane
import LpiEffSymbol

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates
open SupportCompletion NonorthogonalBalancing
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

theorem bridge_shift (P : Sq D) (h : ℕ → Pol) (B : ∀ n, Sq (Fin n → D))
    {l : ℕ} (hm : ∀ n, Symbolic (B n) - SeriesMove (Letter (P-1)) h n ∈
      (DefectIdeal P)^(l+1)) (u : ℕ) :
    Symbolic (localSum B u) - SeriesMove (Letter P) h u ∈ (DefectIdeal P)^(l+1) := by
  have he := move_congr ((DefectIdeal P)^(l+1)) (Letter (1:Sq D))
    (fun n => Symbolic (B n)) (SeriesMove (Letter (P-1)) h) u hm
  rw [move_move,← letter_add,sub_add_cancel] at he
  rw [symbol_local_sum]
  exact he

theorem bridge_difference {P : Sq D} (hp : P*P=P) (h : ℕ → Pol)
    (hh : ∀ n, Sand P 1 (h n) = h n) (B : ∀ n, Sq (Fin n → D))
    {l : ℕ} (hm : ∀ n, Symbolic (B n) - SeriesMove (Letter (P-1)) h n ∈
      (DefectIdeal P)^(l+1)) (u : ℕ) :
    Symbolic (localSum B u - Tens u P * localSum B u) ∈ (DefectIdeal P)^(l+1) := by
  have hx := bridge_shift P h B hm u
  have hy := compatible_left P P hp hx
  have hh' : (fun i => Sand P 1 (h i)) = h := funext hh
  rw [map_sub,sand_symbol,bridge_tens_unit,Matrix.mul_one,sand_move,hp,
    Matrix.mul_one,hh'] at hy
  rw [bridge_symbol_sub]
  simpa only [sub_sub_sub_cancel_right] using Ideal.sub_mem _ hx hy

end LocalPolynomialInterpolation
