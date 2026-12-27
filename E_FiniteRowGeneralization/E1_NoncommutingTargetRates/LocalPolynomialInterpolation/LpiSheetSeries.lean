import LpiSheet
import LpiSeriesResult

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial
variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    (V : T → Submodule ℂ (D → ℂ))

local notation "Pol" => MvPolynomial (D × D) ℂ

theorem sheet_series_aux (P : Finset T → Sq D) (hp : Grid P)
    (he : P ∅ = Ortho (⨅ i, V i)) (hr : ∀ i, P (univ.erase i) = Ortho (V i)) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ l : ℕ, 1 ≤ l →
      ∃ g : ℕ → Pol, Jet (1-Ortho (⨅ i, V i)) (c*l) (C^l) g ∧
        ∀ i : T, ∃ f : ℕ → Pol, (∀ n, Sand (Ortho (V i)) 1 (f n) = f n) ∧
          MatchJet (Ortho (V i)) 1 l f g := by
  obtain ⟨c,hc,C,hC,h⟩ := grid_series P hp
  refine ⟨c,hc,C,hC,?_⟩
  intro l hl
  obtain ⟨g,hg,hm⟩ := h l hl
  rw [he] at hg
  refine ⟨g,hg,?_⟩
  intro i
  have hi := hm i
  rw [hr i] at hi
  exact hi

end LocalPolynomialInterpolation
