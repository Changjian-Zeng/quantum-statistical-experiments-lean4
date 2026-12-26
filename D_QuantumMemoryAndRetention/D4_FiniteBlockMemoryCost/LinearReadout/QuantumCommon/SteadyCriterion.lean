import QuantumCommon.SteadyStrip
import QuantumCommon.SteadyAverage

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {E : Type} [Fintype E] [DecidableEq E]
variable {β : Type} [Fintype β] [DecidableEq β]

open Real
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

/-- A conditional finite trace comparison. The boundary estimates and
the identification of the first moment must come from the chosen expansion. -/
theorem steady_criterion {ρ : Matrix F F ℂ} {ω : Matrix β β ℂ}
    {Ω : Matrix (E × β) (E × β) ℂ}
    (hρ : IsQuantumState ρ) (hw : IsQuantumState ω) (hf : auxMarginal Ω = ω)
    (p : I → ℝ) (hp : ∑ i, p i = 1)
    (Z : Matrix (E × β) (E × β) ℂ)
    (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ) (D : I → Matrix β β ℂ)
    (W : Matrix β β ℂ) (a b : ℝ)
    (R : Matrix F F ℂ) (S : Matrix (E × β) (E × β) ℂ)
    (hr : R = (∑ i, (p i:ℂ) • P i) + (a:ℂ) • (1 : Matrix F F ℂ))
    (hs : S = (∑ i, (p i:ℂ) • (Q i ⊗ₖ (1 : Matrix β β ℂ))) + (b:ℂ) • 1 +
      (1 : Matrix E E ℂ) ⊗ₖ W)
    (hn : ∀ i, 0 ≤ p i) (c : I → J → ℂ) (l : I → J → ℝ)
    (h0 : ∀ i z, Complex.re z = 0 → ‖stripScalar (c i) (l i) z‖ ≤ 1)
    (h1 : ∀ i z, Complex.re z = 1 → ‖stripScalar (c i) (l i) z‖ ≤ 1)
    (he : ∀ i, stripScalar (c i) (l i) 0 = 1)
    (hd : ∀ i, 2 * (∑ j, c i j * (l i j:ℂ)).re =
      steadyValue Ω (Z - jointField (Q i) (D i)) +
      steadyValue (ρ ⊗ₖ ω) (jointField (P i) (D i) - jointField R W)) :
    steadyValue Ω (Z - S) ≤ a - b := by
  apply sub_nonpos.mp
  rw [← steady_weighted hρ hw hf p hp Z P Q D W a b R S hr hs]
  apply Finset.sum_nonpos
  intro i _
  rw [← hd i]
  exact mul_nonpos_of_nonneg_of_nonpos (hn i) (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) (steady_strip_deriv (c i) (l i) (h0 i) (h1 i) (he i)).2)

end QuantumCommon
