import LpiBridgeLift
import LpiBridgeMove
import LpiEffFiber
import LpiKillMain

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates
open SupportCompletion NonorthogonalBalancing
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

theorem bridge_rare {P : Sq D} (hp : P*P=P) (h : ℕ → Pol)
    (hh : ∀ n, Sand P 1 (h n) = h n) (B : ∀ n, Sq (Fin n → D))
    (hb : ∀ n, SlotSymm (B n)) {l : ℕ} (hm : ∀ n, Symbolic (B n) - SeriesMove (Letter (P-1)) h n ∈
      (DefectIdeal P)^(l+1)) (u : ℕ) :
    rareSpace P u l ≤ LinearMap.ker (localSum B u - Tens u P * localSum B u).mulVecLin := by
  have hs := eff_local_symm hb u
  exact symbol_kill P hp _ (bridge_sub hs (bridge_mul (bridge_tens _) hs))
    (bridge_difference hp h hh B hm u)

end LocalPolynomialInterpolation
