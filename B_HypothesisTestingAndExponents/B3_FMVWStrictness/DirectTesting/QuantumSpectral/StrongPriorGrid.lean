import QuantumSpectral.StrongHull
import QuantumSpectral.StrongEquator

namespace QuantumSpectral
open scoped MatrixOrder ComplexOrder

/-- One prior on scaled equatorial states dominates all powers up to the
chosen cutoff, using the same labels and weights at every length. -/
theorem equator_prior_grid (r : ℝ) (N : ℕ) :
    ∃ P : Fin (N+1) → Space 2, (∀ i, P i ∈ augmentedTests equator r) ∧
      ∃ w : Fin (N+1) → ℝ, Prior w ∧
        ∀ n ≤ N, MixedDom P (Real.exp (r - Real.log 2) • phaseState 0) n w := by
  obtain ⟨p,w,hw,dom⟩ := phase_blocks N
  let c := Real.exp (r - Real.log 2)
  refine ⟨fun i => c • (phaseFamily ∘ p) i,?_,w,hw,fun n hn =>
    (mixed_scale (phaseFamily ∘ p) (phaseState 0) (Real.exp_pos _) n w).mpr (dom n hn)⟩
  intro i
  refine Or.inr ⟨equatorPoint (p i),⟨p i,rfl⟩,?_⟩
  change Real.exp r • equatorPoint (p i) = c • phaseFamily (p i)
  rw [equatorPoint, smul_smul]
  unfold c
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), div_eq_mul_inv]

end QuantumSpectral
