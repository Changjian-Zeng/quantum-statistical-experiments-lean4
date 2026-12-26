import DensityBound

noncomputable section
namespace CircleLimits
open Matrix QCert ExteriorPowers QuantumCommon WindowBridge BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {L D : Type} [Fintype L] [Fintype D] [DecidableEq D] [Nonempty D]
    {W : L → Sq D}

theorem direction_interval (h : ∀ i, (W i).PosDef) :
    ∃ l K : ℝ, 0 < l ∧ 0 < K ∧ ∀ i,
      l • (1 : Sq D) ≤ W i ∧ W i ≤ (K * l) • (1 : Sq D) := by
  cases isEmpty_or_nonempty L with
  | inl empty => exact ⟨1, 1, one_pos, one_pos, fun i => isEmptyElim i⟩
  | inr inhabited =>
    let f : L × D → ℝ := fun t => (h t.1).1.eigenvalues t.2
    have p (t : L × D) : 0 < f t := (h t.1).eigenvalues_pos t.2
    obtain ⟨a, _, low⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨b, _, high⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    refine ⟨f a, f b / f a, p a, div_pos (p b) (p a), ?_⟩
    intro i
    obtain ⟨P, proj, _, repr⟩ := eigen_projection (h i).1
    rw [div_mul_cancel₀ _ (p a).ne', ← repr, binEval, ← proj.total, Finset.smul_sum,
      Finset.smul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro j _
      exact smul_le_smul_of_nonneg_right (low (i, j) (Finset.mem_univ _))
        (atAngle_proj_pos (proj.herm j) (proj.idem j)).nonneg
    · apply Finset.sum_le_sum
      intro j _
      exact smul_le_smul_of_nonneg_right (high (i, j) (Finset.mem_univ _))
        (atAngle_proj_pos (proj.herm j) (proj.idem j)).nonneg

theorem direction_box (h : ∀ i, (W i).PosDef) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ x : D → ℂ, star x ⬝ᵥ x = 1 →
      (W i).det.re / (star x ⬝ᵥ (W i *ᵥ x)).re ^ Fintype.card D ≤ K := by
  obtain ⟨l, K, p, u, interval⟩ := direction_interval h
  refine ⟨K ^ (Fintype.card D - 1), pow_pos u _, ?_⟩
  intro i x e
  exact direction_density_sharp (h i) p u (interval i).1 (interval i).2 e

end CircleLimits
#print axioms CircleLimits.direction_interval
#print axioms CircleLimits.direction_box
