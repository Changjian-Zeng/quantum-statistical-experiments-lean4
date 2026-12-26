import QuantumCommon.Select

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι ο τ : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

theorem reset_trace_sum (A : Matrix ι ι ℂ) :
    (∑ a : ο, ∑ j : ι, Matrix.single a j (1 : ℂ) * A * Matrix.single j a (1 : ℂ)) =
      A.trace • (1 : Matrix ο ο ℂ) := by
  simp only [Matrix.single_mul_mul_single,one_mul,mul_one]
  ext i k
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Matrix.trace, ite_and]

theorem constant_state_channel (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Matrix ο ο ℂ) (hb : IsQuantumState B) :
    ∃ Φ : CPTPMap ι ο, ∀ A : Matrix ι ι ℂ, Φ.apply A = A.trace • B := by
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.1.nonneg
  rw [Matrix.star_eq_conjTranspose] at hD
  let K := fun p : ο × ι => Dᴴ * Matrix.single p.1 p.2 (1 : ℂ)
  let e := Fintype.equivFin (ο × ι)
  have htp : ∑ r, (K (e.symm r))ᴴ * K (e.symm r) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, K, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_single,star_one,Matrix.conjTranspose_conjTranspose]
    simp_rw [← Matrix.mul_assoc, Matrix.mul_assoc _ D Dᴴ]
    rw [Finset.sum_comm, reset_trace_sum, Matrix.trace_mul_comm, ← hD, hb.2, one_smul]
  refine ⟨{krausLen := Fintype.card (ο × ι), kraus := fun r => K (e.symm r),
           trace_preserving := htp}, ?_⟩
  intro A
  change ∑ r, K (e.symm r) * A * (K (e.symm r))ᴴ = _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, K, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_single,star_one,Matrix.conjTranspose_conjTranspose]
  simp_rw [Matrix.mul_assoc Dᴴ _ A, ← Matrix.mul_assoc _ _ D, Matrix.mul_assoc Dᴴ]
  simp_rw [← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [reset_trace_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,← hD]

theorem prepared_constant {X : τ → Matrix ι ι ℂ} (hx : ∀ i, IsQuantumState (X i))
    (B : Matrix ο ο ℂ) (hb : IsQuantumState B) : Prepared X (fun _ => B) := by
  obtain ⟨Φ,hΦ⟩ := constant_state_channel (Fin 1 → ι) B hb
  refine ⟨1,by decide,Φ,?_⟩
  intro i
  rw [hΦ, tensorPowerMat_trace, (hx i).2, one_pow,one_smul]

end QuantumCommon

