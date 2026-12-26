import RealOrbit
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
namespace LieMemory
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

private theorem exp_diagonal_action (s : Fin d → ℝ) (X : Space d) (i j : Fin d) :
    (exp (diagonal (Complex.ofReal ∘ s)) * X * exp (-diagonal (Complex.ofReal ∘ s))) i j =
      (Real.exp (s i - s j) : ℂ) * X i j := by
  rw [diagonal_neg,Matrix.exp_diagonal,Matrix.exp_diagonal,mul_diagonal,diagonal_mul,
    Pi.coe_exp,Pi.coe_exp,Function.comp_apply,Function.comp_apply,
    ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,Complex.ofReal_sub,
    sub_eq_add_neg,Complex.exp_add,mul_right_comm]

private theorem real_diagonal_projection (s : Fin d → ℝ)
    (Q : Space d →ₗ[ℂ] Space d)
    (hQ : ∀ Z, Q (exp (diagonal (Complex.ofReal ∘ s)) * Z *
      exp (-diagonal (Complex.ofReal ∘ s))) = exp (diagonal (Complex.ofReal ∘ s)) * Q Z *
      exp (-diagonal (Complex.ofReal ∘ s))) (X : Space d) :
    Q (diagonal (Complex.ofReal ∘ s) * X - X * diagonal (Complex.ofReal ∘ s)) =
      diagonal (Complex.ofReal ∘ s) * Q X - Q X * diagonal (Complex.ofReal ∘ s) := by
  let D := diagonal (Complex.ofReal ∘ s)
  change Q (D * X - X * D) = D * Q X - Q X * D
  let b := Matrix.stdBasis ℂ (Fin d) (Fin d)
  rw [← b.sum_repr X,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,map_sum,map_sum,
    Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,map_smul,map_smul,
    Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  congr 1
  let E := b (i,j)
  have one : E = single i j 1 := Matrix.stdBasis_eq_single _ _ _
  have ad : D * E - E * D = ((s i - s j : ℝ) : ℂ) • E := by
    ext k l
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,one,single_apply]
    split_ifs with h
    · obtain ⟨rfl,rfl⟩ := h
      simp
    simp
  have con : exp D * E * exp (-D) = (Real.exp (s i - s j) : ℂ) • E := by
    ext k l
    rw [exp_diagonal_action,Matrix.smul_apply,one,single_apply]
    split_ifs with h
    · obtain ⟨rfl,rfl⟩ := h
      simp
    simp
  change Q (D * E - E * D) = D * Q E - Q E * D
  rw [ad,map_smul]
  have eq := hQ E
  rw [con,map_smul] at eq
  ext k l
  have h := congrArg (fun B : Space d => B k l) eq
  rw [Matrix.smul_apply,smul_eq_mul,exp_diagonal_action] at h
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,diagonal_mul,mul_diagonal,
    Function.comp_apply,Function.comp_apply,mul_comm (Q E k l),← sub_mul,← Complex.ofReal_sub]
  rcases mul_eq_mul_right_iff.mp h with h|h
  · rw [Real.exp_injective (Complex.ofReal_injective h)]
  rw [h,mul_zero,mul_zero]

theorem log_projection {H : Space d} (hh : H.IsHermitian)
    (Q : Space d →ₗ[ℂ] Space d)
    (hQ : ∀ Z, Q (exp H * Z * (exp H)⁻¹) = exp H * Q Z * (exp H)⁻¹)
    (X : Space d) : Q (action H X) = action H (Q X) := by
  let s := hh.eigenvalues
  let D := diagonal (Complex.ofReal ∘ s)
  let F : Space d ≃ₐ[ℂ] Space d :=
    (Unitary.conjStarAlgAut ℂ (Space d) hh.eigenvectorUnitary).toAlgEquiv
  have diag : F D = H := hh.spectral_theorem.symm
  let A : Space d := hh.eigenvectorUnitary
  let U : (Space d)ˣ := ⟨A,Aᴴ,Unitary.mul_star_self_of_mem hh.eigenvectorUnitary.2,
    Unitary.star_mul_self_of_mem hh.eigenvectorUnitary.2⟩
  have he (Y : Space d) : F (exp Y) = exp (F Y) := (Matrix.exp_units_conj U Y).symm
  let R := F.symm.toLinearMap.comp (Q.comp F.toLinearMap)
  have back (Y : Space d) : F (R Y) = Q (F Y) := F.apply_symm_apply _
  have hr (Z : Space d) : R (exp D * Z * exp (-D)) = exp D * R Z * exp (-D) := by
    apply F.injective
    rw [back,map_mul F,map_mul F,map_mul F,map_mul F,back,he,he,map_neg,diag,Matrix.exp_neg,hQ]
  have e := congrArg F (real_diagonal_projection s R hr (F.symm X))
  rw [back,map_sub F,map_mul F,map_mul F,map_sub F,map_mul F,map_mul F,back,diag,F.apply_symm_apply] at e
  change Q (Complex.I • (H * X - X * H)) = Complex.I • (H * Q X - Q X * H)
  rw [map_smul,e]

end LieMemory
