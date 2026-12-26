import QuantumCommon.PairEffect

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

def pairColumn (δ : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, c/(δ:ℂ); 0, (Real.sqrt (1 - ‖c/(δ:ℂ)‖^2):ℂ)]

theorem pair_column (hd : 0 < δ) (hc : 2 * ‖c‖ ≤ δ) :
    (∀ j, ∑ t, ‖pairColumn δ c t j‖^2 = 1) ∧
    (∑ t, star (pairColumn δ c t 0) * pairColumn δ c t 1) = c / (δ:ℂ) ∧
    ‖c/(δ:ℂ)‖ ≤ 1/2 := by
  have h : ‖c/(δ:ℂ)‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  refine ⟨?_, by simp [Fin.sum_univ_two,pairColumn], h⟩
  intro j
  fin_cases j
  · simp [Fin.sum_univ_two,pairColumn]
  · have hp : 0 ≤ 1 - ‖c/(δ:ℂ)‖^2 := by nlinarith [norm_nonneg (c/(δ:ℂ))]
    rw [Fin.sum_univ_two]
    change ‖c/(δ:ℂ)‖^2 + ‖(Real.sqrt (1 - ‖c/(δ:ℂ)‖^2):ℂ)‖^2 = 1
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp]
    ring

def pairBranch (v w : F → ℂ) (δ : ℝ) (c : ℂ) : Matrix (Fin 2) F ℂ :=
  Matrix.of fun t i => (Real.sqrt δ:ℂ) *
    (pairColumn δ c t 0 * star (v i) + pairColumn δ c t 1 * star (w i))

private theorem col_norm {v : Fin 2 → ℂ} (hv : ∑ t, ‖v t‖^2 = 1) :
    ∑ t, star (v t) * v t = (1:ℂ) := by
  simp only [mul_comm, Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,hv,Complex.ofReal_one]

theorem pair_branch_gram (v w : F → ℂ) (hd : 0 < δ) (hc : 2 * ‖c‖ ≤ δ) :
    (pairBranch v w δ c)ᴴ * pairBranch v w δ c = pairEffect v w δ c := by
  let X := pairColumn δ c
  obtain ⟨hn,h01,_⟩ := pair_column hd hc
  have h10 : ∑ t, star (X t 1) * X t 0 = star (c/(δ:ℂ)) := by
    rw [← h01,star_sum]
    simp only [star_mul,star_star,X]
  have hs : (Real.sqrt δ:ℂ) * (Real.sqrt δ:ℂ) = (δ:ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  have hc' : (δ:ℂ) * (c/(δ:ℂ)) = c := mul_div_cancel₀ _ (by exact_mod_cast hd.ne')
  have hc'' : (δ:ℂ) * star (c/(δ:ℂ)) = star c := by
    simpa only [star_mul',show star (δ:ℂ) = (δ:ℂ) by simp] using congrArg star hc'
  ext i j
  rw [Matrix.mul_apply]
  have hh (t) : star (pairBranch v w δ c t i) * pairBranch v w δ c t j =
      (δ:ℂ) * ((star (X t 0)*X t 0)*(v i * star (v j)) +
        (star (X t 1)*X t 1)*(w i * star (w j)) +
        (star (X t 0)*X t 1)*(v i * star (w j)) +
        (star (X t 1)*X t 0)*(w i * star (v j))) := by
    simp only [pairBranch,Matrix.of_apply,star_mul',star_add,star_star,
      show star (Real.sqrt δ:ℂ) = (Real.sqrt δ:ℂ) by simp,X]
    rw [← hs]
    ring
  simp only [conjTranspose_apply, hh, ← Finset.mul_sum, Finset.sum_add_distrib,← Finset.sum_mul]
  have h0 : ∑ t, star (X t 0)*X t 0 = 1 := col_norm (hn 0)
  have h1 : ∑ t, star (X t 1)*X t 1 = 1 := col_norm (hn 1)
  rw [h0,h1,h10,show ∑ t, star (X t 0)*X t 1 = c/(δ:ℂ) from h01]
  simp only [pairEffect,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecProj_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,one_mul,mul_add,← mul_assoc,hc',hc'']

end QuantumCommon
