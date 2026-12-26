import MeasuredBound
noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {d k m : ℕ} {α : Type} [Fintype α] [DecidableEq α]

def siteTensor (N : Fin m → Space d) : Matrix (Word d m) (Word d m) ℂ :=
  Matrix.of fun i j => ∏ t, N t (i t) (j t)

theorem site_apply (N : Fin m → Space d) (i j : Word d m) :
    siteTensor N i j = ∏ t, N t (i t) (j t) := rfl

theorem site_mul (P Q : Fin m → Space d) :
    siteTensor P * siteTensor Q = siteTensor (fun t => P t * Q t) := by
  ext x y
  rw [Matrix.mul_apply,site_apply]
  simp only [site_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => P t (x t) j * Q t j (y t))).symm

theorem site_adjoint (N : Fin m → Space d) :
    (siteTensor N)ᴴ = siteTensor (fun t => (N t)ᴴ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply,site_apply,RCLike.star_def,map_prod]

theorem site_trace (N : Fin m → Space d) :
    (siteTensor N).trace = ∏ t, (N t).trace := by
  simp only [Matrix.trace, Matrix.diag, site_apply]
  exact (Fintype.prod_sum (fun t i => N t i i)).symm

theorem site_positive {N : Fin m → Space d} (hn : ∀ t, 0 ≤ N t) :
    0 ≤ siteTensor N := by
  let P := fun t => CFC.sqrt (N t)
  have e (t : Fin m) : (P t)ᴴ * P t = N t := by
    have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (N t))).isHermitian
    rw [show (P t)ᴴ = P t from h.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hn t)
  have eq : (siteTensor P)ᴴ * siteTensor P = siteTensor N := by
    rw [site_adjoint,site_mul,funext e]
  rw [← eq]
  exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)

def wordEffect (N : Fin k → Space d) (w : Word k m) := siteTensor (fun i => N (w i))

theorem wordEffect_nonneg {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i) (w : Word k m) :
    0 ≤ wordEffect N w := site_positive fun _ => hn _

theorem wordEffect_sum {N : Fin k → Space d} (total : ∑ i, N i = 1) :
    ∑ w : Word k m, wordEffect N w = 1 := by
  rw [← tensorPowerMat_one (idx := Fin d) m]
  ext i j
  simp only [Matrix.sum_apply,wordEffect,site_apply,tensorPowerMat_apply]
  rw [← Fintype.prod_sum (fun t x => N x (i t) (j t))]
  simp only [← Matrix.sum_apply,total]

omit [Fintype α] in
theorem wordEffect_with_identity {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i)
    (total : ∑ i, N i = 1) :
    (∀ w : Word k m, 0 ≤ wordEffect N w ⊗ₖ (1 : Matrix α α ℂ)) ∧
    ∑ w : Word k m, wordEffect N w ⊗ₖ (1 : Matrix α α ℂ) = 1 := by
  refine ⟨fun w => Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (wordEffect_nonneg hn w)).kronecker
      (Matrix.PosSemidef.one)),?_⟩
  have h : ∑ w : Word k m, wordEffect N w ⊗ₖ (1 : Matrix α α ℂ) =
      (∑ w : Word k m, wordEffect N w) ⊗ₖ (1 : Matrix α α ℂ) := by
    ext i j
    simp [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]
  rw [h,wordEffect_sum total,one_kronecker_one]

theorem word_probability {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i)
    {ρ : Space d} (hρ : IsQuantumState ρ) (w : Word k m) :
    evaluation (tensorPowerMat ρ m) (wordEffect N w) =
      productLaw m (readout N ρ) w := by
  have realPair (i : Fin k) : (ρ * N i).trace = (readout N ρ i : ℂ) := by
    have h : star ((ρ * N i).trace) = (ρ * N i).trace := by
      rw [← trace_conjTranspose,conjTranspose_mul,
        (Matrix.nonneg_iff_posSemidef.mp (hn i)).isHermitian.eq,hρ.1.isHermitian.eq,
        trace_mul_comm]
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    have a := congrArg Complex.im h
    rw [Complex.star_def,Complex.conj_im] at a
    rw [Complex.ofReal_im]
    linarith
  change (siteTensor (fun _ : Fin m => ρ) * siteTensor (fun i => N (w i))).trace.re = _
  rw [site_mul,site_trace]
  simp_rw [realPair]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rfl

theorem word_probability_aux {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i)
    {ρ : Space d} (hρ : IsQuantumState ρ) {ω : Matrix α α ℂ} (hω : ω.trace = 1)
    (w : Word k m) :
    evaluation (tensorPowerMat ρ m ⊗ₖ ω) (wordEffect N w ⊗ₖ (1 : Matrix α α ℂ)) =
      productLaw m (readout N ρ) w := by
  rw [evaluation,← Matrix.mul_kronecker_mul,trace_kronecker,Matrix.mul_one,hω,mul_one]
  exact word_probability hn hρ w

end LieMemory
