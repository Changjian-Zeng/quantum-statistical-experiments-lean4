import EndAgreement
import EndDerivative

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {K : Set ℝ} {B : ℝ} {Y : ℝ → Space d}

theorem ratio_derivative (hk : IsCompact K) (hm : Measurable Y)
    (hh : ∀ u, (Y u).IsHermitian) (hb : ∀ u, ‖Y u‖ ≤ B) (ho : ∀ u ∉ K, Y u = 0) :
    HasDerivAt (fun s : ℝ => endRatio (expLine_scaled hm hh hb s))
      (I • ((1/2:ℝ) • ∫ u, Y u)) 0 := by
  let S := expLine_scaled hm hh hb
  have h₀ (u : ℝ) : (S 0).P u = 1 := by
    change NormedSpace.exp ((0:ℝ) • Y u) = 1
    rw [zero_smul,NormedSpace.exp_zero]
  have h₁ (s : ℝ) (u : ℝ) (hu : u ∉ K) : (S s).P u = 1 := by
    change NormedSpace.exp (s • Y u) = 1
    rw [ho u hu,smul_zero,NormedSpace.exp_zero]
  rw [← jump_integral hk hm hb ho]
  exact endRatio_deriv (continued_one (S 0) h₀ I) (continued_one (S 0) h₀ (-I))
    (fun s => (end_unitary hk (h₁ s)).2)
    (continued_zero_deriv hk hm hh hb ho (arcSupport_not_I K))
    (continued_zero_deriv hk hm hh hb ho (arcSupport_not_neg_I K))

end LieMemory
