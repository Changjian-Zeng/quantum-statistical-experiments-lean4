import QuantumSpectral.SymmetricEnergy

/-! Symmetric positive factorizations and the Hilbert-Schmidt inequality. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem sym_factor {m n : ℕ} {A : Space (m^n)} (ha : A.PosSemidef)
    (hs : A ∈ symSubalg m n) :
    ∃ B : Space (m^n), B ∈ symSubalg m n ∧ Bᴴ * B = A ∧ B * Bᴴ = A := by
  have hp : IsPSD A := by
    obtain ⟨W, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
    rw [hw, Matrix.star_eq_conjTranspose]
    exact isPSD_conjTranspose_mul W
  refine ⟨_, (isUnitalStarSubalg_symSubalg m n).matPosRpow_mem hs ha.isHermitian (1/2), ?_⟩
  rw [(isPSD_matPosRpow ha.isHermitian (1/2)).1.eq,
    matPosRpow_mul_matPosRpow ha.isHermitian, add_halves, matPosRpow_one_eq_self hp]
  exact ⟨rfl,rfl⟩

theorem sq_cauchy {d : ℕ} (X Y : Space d) :
    ‖(Xᴴ * Y).trace‖ ≤ Real.sqrt (sq X) * Real.sqrt (sq Y) := by
  have entries : (Xᴴ * Y).trace =
      ∑ i : Fin d × Fin d, star (X i.1 i.2) * Y i.1 i.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [entries, sq_letters, sq_letters]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d × Fin d => ‖X i.1 i.2‖) (fun i => ‖Y i.1 i.2‖))

end QuantumSpectral
