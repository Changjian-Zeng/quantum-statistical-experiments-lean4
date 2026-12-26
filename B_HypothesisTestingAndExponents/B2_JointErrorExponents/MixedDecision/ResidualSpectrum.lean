import ResidualInvariant

noncomputable section
namespace MultipleDecisions
open Matrix
open scoped MatrixOrder ComplexOrder

variable {H J K L M C D : Type} [Fintype H] [Fintype J] [Fintype K] [Fintype L]
  [Fintype M] [Fintype C] [Fintype D] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [DecidableEq M] [DecidableEq C] [DecidableEq D]
  {A B T S P Q : Matrix H H ℂ} {a b : ℝ}
  {U : Matrix H C ℂ} {V : Matrix H D ℂ} {x : C → ℝ} {y : D → ℝ}

theorem residual_loss_view (ha : A.IsHermitian) (hb : B.IsHermitian)
    (r : ResidualBasis J K A T P a) (s : ResidualBasis L M B S Q b)
    (iu : Uᴴ * U = 1) (iv : Vᴴ * V = 1)
    (pu : U * Uᴴ = T) (pv : V * Vᴴ = S)
    (hu : A * U = U * diagonal (fun i => (x i : ℂ)))
    (hv : B * V = V * diagonal (fun i => (y i : ℂ))) (f : ℝ → ℝ → ℝ) :
    residualPair f U x V y - residualPair f r.rest r.u s.rest s.u = residualLoss f r s := by
  unfold residualLoss
  rw [residual_pair_invariant ha hb iu r.full_iso iv s.full_iso
    (pu.trans r.full_range.symm) (pv.trans s.full_range.symm) hu r.full_spec hv s.full_spec f]

theorem residual_spectrum [DecidableEq H] {I : Type} {G : I → Type}
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {A T P : I → Matrix H H ℂ} {a : I → ℝ}
    (ha : ∀ i, (A i).PosSemidef) (r : ∀ i, FrameResidual (T i) (P i))
    (ct : ∀ i, Commute (T i) (A i)) (cp : ∀ i, Commute (P i) (A i)) (hn : ∀ i, 0 ≤ a i)
    (cap : ∀ i, (a i • (1 : Matrix H H ℂ) - P i * A i * P i).PosSemidef) :
    ∃ (d e : I → H → ℝ)
      (rows : ∀ i, ResidualBasis (ResidualIndex (d i)) (ResidualIndex (e i))
        (A i) (T i) (P i) (a i)),
      ∀ (U : ∀ i, Matrix H (G i) ℂ) (x : ∀ i, G i → ℝ),
      (∀ i, (U i)ᴴ * U i = 1) → (∀ i, U i * (U i)ᴴ = T i) →
      (∀ i, A i * U i = U i * diagonal (fun j => (x i j : ℂ))) →
      ∀ i j, let loss := residualPair residualHarmonic (U i) (x i) (U j) (x j) -
        residualPair residualHarmonic (rows i).rest (rows i).u (rows j).rest (rows j).u
      0 ≤ loss ∧ loss ≤ a i * (P i * T j).trace.re + a j * (T i * P j).trace.re ∧
      loss ≤ (a i+a j) * (∑ u, ∑ v, ‖(T i*T j) u v‖^2) ∧
      ((T i-P i) * (T j-P j) = 0 → (rows i).restᴴ * (rows j).rest = 0) := by
  obtain ⟨d,e,rows,all⟩ := residual_basis_family ha r ct cp hn cap
  refine ⟨d,e,rows,?_⟩
  intro U x hi hp hs i j
  dsimp only
  rw [residual_loss_view (ha i).isHermitian (ha j).isHermitian
    (rows i) (rows j) (hi i) (hi j) (hp i) (hp j) (hs i) (hs j)]
  exact all i j

end MultipleDecisions
