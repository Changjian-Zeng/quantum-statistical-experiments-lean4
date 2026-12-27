import LpiRecursion

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
theorem grid_series (P : Finset T → Sq D) (hp : Grid P) :
    ∃ c : ℕ, 1 ≤ c ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ l : ℕ, 1 ≤ l →
      ∃ g : ℕ → Pol, Jet (1 - P ∅) (c*l) (C^l) g ∧
        ∀ i : T, ∃ f : ℕ → Pol, (∀ n, Sand (P (univ.erase i)) 1 (f n) = f n) ∧
          MatchJet (P (univ.erase i)) 1 l f g := by
  obtain ⟨c,hc,C,hC,hg⟩ := grid_stages P hp (Fintype.card T)
  refine ⟨c,hc,C,hC,?_⟩
  intro l hl
  obtain ⟨g,h⟩ := hg l hl
  have hu := h.1 univ (le_of_eq card_univ)
  have he := hp.2.2.2
  rw [he] at hu
  refine ⟨g univ,hu,?_⟩
  intro i
  let s := (univ : Finset T).erase i
  have hm := h.2 s univ (le_of_eq card_univ) (subset_univ _)
  rw [he] at hm
  refine ⟨g s,?_,hm⟩
  intro n
  have hs := (h.1 s (card_le_univ _)).2.2.1 n
  have ht : P s * (P s-P ∅) = P s-P ∅ := by
    rw [Matrix.mul_sub,hp.1,(hp.2.1 ∅ s (empty_subset _)).1]
  change Sand (P s) 1 (g s n) = g s n
  conv_lhs => arg 2; rw [← hs]
  rw [← AlgHom.comp_apply,sand_comp,ht,Matrix.mul_one,hs]


end LocalPolynomialInterpolation
