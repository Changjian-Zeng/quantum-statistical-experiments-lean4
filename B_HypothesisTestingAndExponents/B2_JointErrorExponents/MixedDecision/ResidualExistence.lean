import ResidualColumns

noncomputable section
namespace MultipleDecisions
open Matrix
open scoped MatrixOrder ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] {A T P : Matrix H H ℂ} {a : ℝ}

theorem residual_basis_exists (ha : A.PosSemidef) (r : FrameResidual T P)
    (ct : Commute T A) (cp : Commute P A) (hn : 0 ≤ a)
    (cap : (a • (1 : Matrix H H ℂ) - P * A * P).PosSemidef) :
    ∃ d e : H → ℝ, Nonempty (ResidualBasis (ResidualIndex d) (ResidualIndex e) A T P a) := by
  obtain ⟨d,U,x,hi,hu,hx,nx⟩ := residual_columns ha r.common cp
  obtain ⟨e,V,y,hj,hv,hy,ny⟩ := residual_columns ha r.projection (residual_reduces ct cp)
  have fix : P * U = U := by rw [← hu,Matrix.mul_assoc,hi,Matrix.mul_one]
  exact ⟨d,e,⟨⟨r,U,V,x,y,hi,hj,hu,hv,hx,hy,nx,ny,residual_spec_cap cap hi fix cp hx,hn⟩⟩⟩

theorem residual_basis_family {I : Type} {A T P : I → Matrix H H ℂ} {a : I → ℝ}
    (ha : ∀ i, (A i).PosSemidef) (r : ∀ i, FrameResidual (T i) (P i))
    (ct : ∀ i, Commute (T i) (A i)) (cp : ∀ i, Commute (P i) (A i)) (hn : ∀ i, 0 ≤ a i)
    (cap : ∀ i, (a i • (1 : Matrix H H ℂ) - P i * A i * P i).PosSemidef) :
    ∃ (d e : I → H → ℝ)
      (rows : ∀ i, ResidualBasis (ResidualIndex (d i)) (ResidualIndex (e i))
        (A i) (T i) (P i) (a i)), ∀ i j,
      0 ≤ residualLoss residualHarmonic (rows i) (rows j) ∧
      residualLoss residualHarmonic (rows i) (rows j) ≤
        a i * (P i * T j).trace.re + a j * (T i * P j).trace.re ∧
      residualLoss residualHarmonic (rows i) (rows j) ≤
        (a i+a j) * (∑ u, ∑ v, ‖(T i*T j) u v‖^2) ∧
      ((T i-P i) * (T j-P j) = 0 → (rows i).restᴴ * (rows j).rest = 0) := by
  choose d e w using fun i => residual_basis_exists (ha i) (r i) (ct i) (cp i) (hn i) (cap i)
  let rows := fun i => Classical.choice (w i)
  refine ⟨d,e,rows,fun i j => ?_⟩
  obtain ⟨nn,up⟩ := residual_harmonic_family rows i j
  exact ⟨nn,up,residual_harmonic_overlap (rows i) (rows j),
    residual_basis_orthogonal (rows i) (rows j)⟩

end MultipleDecisions
