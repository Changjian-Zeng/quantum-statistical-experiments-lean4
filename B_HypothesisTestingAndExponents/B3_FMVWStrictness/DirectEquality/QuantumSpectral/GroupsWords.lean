import QuantumSpectral.Splitting

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

/-- The multiplicities of letters in the eigenvalue word, not a sorted
list of the distinct numerical eigenvalues. -/
def spectralTag (m n : ℕ) (i : Fin (m^n)) : Fin m → Fin (n+1) :=
  tagOf (tupleEquivPow m n i)

def spectralProduct (x : Fin m → ℝ) (k : Fin m → Fin (n+1)) : ℝ :=
  ∏ i, (x i) ^ (k i).val

theorem spectralProduct_nonneg {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i)
    (k : Fin m → Fin (n+1)) : 0 ≤ spectralProduct x k :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _

theorem tensor_diag_tag (x : Fin m → ℝ) (n : ℕ) :
    matTensorPow (diagonal fun i => (x i : ℂ)) n =
      diagonal fun i => (spectralProduct x (spectralTag m n i) : ℂ) := by
  ext i j
  obtain ⟨u,rfl⟩ := (tupleEquivPow m n).symm.surjective i
  obtain ⟨v,rfl⟩ := (tupleEquivPow m n).symm.surjective j
  rw [matTensorPow_apply_tuple]
  by_cases h : u = v
  · subst v
    simp only [diagonal_apply_eq,spectralTag,Equiv.apply_symm_apply]
    simpa only [spectralProduct,monomialAt,Complex.ofReal_prod,Complex.ofReal_pow]
      using prod_letters u (fun i => (x i : ℂ))
  · rw [diagonal_apply_ne _ (fun e => h ((tupleEquivPow m n).symm.injective e))]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

theorem tensor_diag_spectral {B : Space m} (pb : B.PosSemidef) (n : ℕ) :
    ∃ (U : Space (m^n)) (b : (Fin m → Fin (n+1)) → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ k, 0 ≤ b k) ∧
      matTensorPow B n =
        U * diagonal (fun i => (b (spectralTag m n i) : ℂ)) * Uᴴ := by
  let V : Space m := pb.isHermitian.eigenvectorUnitary
  let a := pb.isHermitian.eigenvalues
  have hv : Vᴴ * V = 1 := pb.isHermitian.eigenvectorUnitary.property.1
  have vh : V * Vᴴ = 1 := pb.isHermitian.eigenvectorUnitary.property.2
  refine ⟨matTensorPow V n,spectralProduct a,?_,?_,spectralProduct_nonneg pb.eigenvalues_nonneg,?_⟩
  · rw [word_adj,← word_mul,hv,tensor_one]
  · rw [word_adj,← word_mul,vh,tensor_one]
  · rw [← tensor_diag_tag, word_adj,← word_mul,← word_mul]
    exact congrArg (fun Z => matTensorPow Z n) (isHermitian_spectral_eq pb.isHermitian)

end QuantumSpectral

#print axioms QuantumSpectral.spectralTag
#print axioms QuantumSpectral.spectralProduct
#print axioms QuantumSpectral.spectralProduct_nonneg
#print axioms QuantumSpectral.tensor_diag_tag
#print axioms QuantumSpectral.tensor_diag_spectral
