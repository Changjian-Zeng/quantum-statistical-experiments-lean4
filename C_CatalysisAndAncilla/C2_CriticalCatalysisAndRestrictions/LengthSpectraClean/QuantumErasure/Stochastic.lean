import QuantumErasure.Readout

namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- Every finite column-stochastic matrix acts on diagonal inputs by one
    common Kraus channel. No support or normalization assumptions on x. -/
theorem stochastic_channel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (K : κ → ι → ℝ) (hn : ∀ k i, 0 ≤ K k i) (hs : ∀ i, ∑ k, K k i = 1) :
    ∃ Φ : CPTPMap ι κ, ∀ x : ι → ℝ,
      Φ.apply (diagonal (fun i => (x i : ℂ))) =
        diagonal (fun k => ((∑ i, K k i * x i : ℝ) : ℂ)) := by
  let E := fun k => diagonal (fun i => (K k i : ℂ))
  have hp : ∀ k, (E k).PosSemidef := by
    intro k
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast hn k i
  have he : ∑ k, E k = 1 := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simp only [E, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact_mod_cast hs i
    · simp [E, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  obtain ⟨Φ, hΦ⟩ := channel_of_effects E hp he
  refine ⟨Φ, fun x => ?_⟩
  rw [hΦ]
  simp [E, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

end QuantumErasure
