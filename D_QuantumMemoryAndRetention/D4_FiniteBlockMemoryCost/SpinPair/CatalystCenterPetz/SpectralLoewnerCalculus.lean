module

public import CatalystCenterPetz.FixedPointCommutant
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Spectral Functional Calculus, Direct Sums, Hilbert–Schmidt Norm, and Loewner–Heinz Monotonicity

This module develops the finite-dimensional operator calculus shared across the catalyst center
reduction and the universal Petz / Loewner data-processing theorems:

1. **Matrix Direct Sums (`matDirectSum`, `⊕ₘ`)** on `Fin (d₁ + d₂)` via `finSumFinEquiv`, with
   preservation of Hermiticity, positive semidefiniteness, strict positive definiteness, trace,
   and the Loewner partial order;
2. **Basis-Independent Spectral Functional Calculus (`matCFC`) and Real Powers (`matPosRpow`)**,
   proving unitary-diagonalization invariance (`matCFC_eq_of_unitary_diag`), unitary covariance,
   positive scalar homogeneity, direct-sum distributivity, and Kronecker tensor multiplicativity;
3. **Full Loewner–Heinz Operator Monotonicity Theorem (`loewner_matPosRpow_mono_pd` and
   `loewner_matPosRpow_mono_psd`)**:
   - First-principles proof for all real exponents `r ∈ (0, 1]` on both strictly positive definite
     and general positive semidefinite matrices (`0 ≼ A ≼ B ⟹ A^r ≼ B^r`) via operator inversion
     antitonicity, square-root monotonicity, Pedersen's midpoint convexity lemma on dyadic
     rationals, and spectral continuity;
4. **Hilbert–Schmidt Norm (`hsNormSq`, `hsNorm`)**, inner-product Cauchy–Schwarz inequality, and
   triangle inequalities (`hsNorm_add_le`, `hsNorm_sum_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate

/-! ## 1. Matrix Direct Sums on `Fin (d₁ + d₂)` -/

/-- Block-diagonal direct sum `A ⊕ₘ B` on `Fin (d₁ + d₂)` via `finSumFinEquiv`. -/
def matDirectSum {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ :=
  Matrix.of fun p q =>
    match finSumFinEquiv.symm p, finSumFinEquiv.symm q with
    | Sum.inl i₁, Sum.inl j₁ => A i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => B i₂ j₂
    | _, _ => 0

infixl:65 " ⊕ₘ " => matDirectSum

lemma matDirectSum_apply_inl_inl {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (i j : Fin d₁) :
    (A ⊕ₘ B) (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = A i j := by
  simp [matDirectSum]

lemma matDirectSum_apply_inr_inr {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (i j : Fin d₂) :
    (A ⊕ₘ B) (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = B i j := by
  simp [matDirectSum]

lemma matDirectSum_apply_inl_inr {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (i : Fin d₁) (j : Fin d₂) :
    (A ⊕ₘ B) (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
  simp [matDirectSum]

lemma matDirectSum_apply_inr_inl {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (i : Fin d₂) (j : Fin d₁) :
    (A ⊕ₘ B) (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
  simp [matDirectSum]

lemma matDirectSum_conjTranspose {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A ⊕ₘ B)ᴴ = Aᴴ ⊕ₘ Bᴴ := by
  ext p q
  simp only [matDirectSum, conjTranspose_apply, Matrix.of_apply]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂ <;> simp

lemma matDirectSum_add {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ + A₂) ⊕ₘ (B₁ + B₂) = (A₁ ⊕ₘ B₁) + (A₂ ⊕ₘ B₂) := by
  ext p q
  simp only [matDirectSum, Matrix.add_apply, Matrix.of_apply]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂ <;> simp

lemma matDirectSum_sub {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ - A₂) ⊕ₘ (B₁ - B₂) = (A₁ ⊕ₘ B₁) - (A₂ ⊕ₘ B₂) := by
  ext p q
  simp only [matDirectSum, Matrix.sub_apply, Matrix.of_apply]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂ <;> simp

lemma matDirectSum_smul {d₁ d₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (c • A) ⊕ₘ (c • B) = c • (A ⊕ₘ B) := by
  ext p q
  simp only [matDirectSum, Matrix.smul_apply, Matrix.of_apply]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂ <;> simp

lemma finSumFinEquiv_inl_ne_inr {d₁ d₂ : ℕ} (i₁ : Fin d₁) (j₂ : Fin d₂) :
    finSumFinEquiv (Sum.inl i₁) ≠ finSumFinEquiv (Sum.inr j₂) :=
  fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)

lemma matDirectSum_one (d₁ d₂ : ℕ) :
    (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊕ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  ext p q
  rw [← finSumFinEquiv.apply_symm_apply p, ← finSumFinEquiv.apply_symm_apply q]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂
  · rw [matDirectSum_apply_inl_inl]
    by_cases h : i₁ = j₁
    · subst h; simp
    · have hne : finSumFinEquiv (Sum.inl i₁ : Fin d₁ ⊕ Fin d₂) ≠ finSumFinEquiv (Sum.inl j₁) :=
        fun heq => h (Sum.inl.inj (finSumFinEquiv.injective heq))
      rw [Matrix.one_apply_ne h, Matrix.one_apply_ne hne]
  · rw [matDirectSum_apply_inl_inr, Matrix.one_apply_ne (finSumFinEquiv_inl_ne_inr i₁ j₂)]
  · rw [matDirectSum_apply_inr_inl, Matrix.one_apply_ne (finSumFinEquiv_inl_ne_inr j₁ i₂).symm]
  · rw [matDirectSum_apply_inr_inr]
    by_cases h : i₂ = j₂
    · subst h; simp
    · have hne : finSumFinEquiv (Sum.inr i₂ : Fin d₁ ⊕ Fin d₂) ≠ finSumFinEquiv (Sum.inr j₂) :=
        fun heq => h (Sum.inr.inj (finSumFinEquiv.injective heq))
      rw [Matrix.one_apply_ne h, Matrix.one_apply_ne hne]

lemma matDirectSum_mul {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ ⊕ₘ B₁) * (A₂ ⊕ₘ B₂) = (A₁ * A₂) ⊕ₘ (B₁ * B₂) := by
  ext p q
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  rw [← finSumFinEquiv.apply_symm_apply p, ← finSumFinEquiv.apply_symm_apply q]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂
  · simp [matDirectSum, Matrix.mul_apply]
  · simp [matDirectSum]
  · simp [matDirectSum]
  · simp [matDirectSum, Matrix.mul_apply]

lemma matDirectSum_diagonal {d₁ d₂ : ℕ} (f₁ : Fin d₁ → ℂ) (f₂ : Fin d₂ → ℂ) :
    Matrix.diagonal f₁ ⊕ₘ Matrix.diagonal f₂ =
      Matrix.diagonal (fun p => Sum.elim f₁ f₂ (finSumFinEquiv.symm p)) := by
  ext p q
  rw [← finSumFinEquiv.apply_symm_apply p, ← finSumFinEquiv.apply_symm_apply q]
  rcases finSumFinEquiv.symm p with i₁ | i₂ <;>
    rcases finSumFinEquiv.symm q with j₁ | j₂
  · rw [matDirectSum_apply_inl_inl]
    by_cases h : i₁ = j₁
    · subst h; simp
    · have hne : finSumFinEquiv (Sum.inl i₁ : Fin d₁ ⊕ Fin d₂) ≠ finSumFinEquiv (Sum.inl j₁) :=
        fun heq => h (Sum.inl.inj (finSumFinEquiv.injective heq))
      rw [diagonal_apply_ne _ h, diagonal_apply_ne _ hne]
  · rw [matDirectSum_apply_inl_inr, diagonal_apply_ne _ (finSumFinEquiv_inl_ne_inr i₁ j₂)]
  · rw [matDirectSum_apply_inr_inl, diagonal_apply_ne _ (finSumFinEquiv_inl_ne_inr j₁ i₂).symm]
  · rw [matDirectSum_apply_inr_inr]
    by_cases h : i₂ = j₂
    · subst h; simp
    · have hne : finSumFinEquiv (Sum.inr i₂ : Fin d₁ ⊕ Fin d₂) ≠ finSumFinEquiv (Sum.inr j₂) :=
        fun heq => h (Sum.inr.inj (finSumFinEquiv.injective heq))
      rw [diagonal_apply_ne _ h, diagonal_apply_ne _ hne]

lemma matDirectSum_trace {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix.trace (A ⊕ₘ B) = Matrix.trace A + Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [matDirectSum]

lemma vecQuad_matDirectSum {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (v : Fin (d₁ + d₂) → ℂ) :
    vecQuad (A ⊕ₘ B) v =
      vecQuad A (fun i => v (finSumFinEquiv (Sum.inl i))) +
      vecQuad B (fun j => v (finSumFinEquiv (Sum.inr j))) := by
  simp only [vecQuad, mulVec, dotProduct, Pi.star_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [matDirectSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [matDirectSum]

lemma isHermitian_matDirectSum {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊕ₘ B).IsHermitian := by
  rw [IsHermitian, matDirectSum_conjTranspose, hA.eq, hB.eq]

lemma isPSD_matDirectSum {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊕ₘ B) := by
  refine ⟨isHermitian_matDirectSum hA.1 hB.1, fun v => ?_⟩
  rw [vecQuad_matDirectSum, Complex.add_re]
  exact add_nonneg (hA.2 _) (hB.2 _)

lemma isPD_matDirectSum {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : IsPD A) (hB : IsPD B) :
    IsPD (A ⊕ₘ B) := by
  refine ⟨isHermitian_matDirectSum hA.1 hB.1, fun v hv => ?_⟩
  rw [vecQuad_matDirectSum, Complex.add_re]
  let v₁ : Fin d₁ → ℂ := fun i => v (finSumFinEquiv (Sum.inl i))
  let v₂ : Fin d₂ → ℂ := fun j => v (finSumFinEquiv (Sum.inr j))
  by_cases hv₁ : v₁ = 0
  · have hv₂ : v₂ ≠ 0 := by
      intro hv₂0
      apply hv
      ext p
      rw [← finSumFinEquiv.apply_symm_apply p]
      rcases finSumFinEquiv.symm p with i | j
      · exact congrFun hv₁ i
      · exact congrFun hv₂0 j
    exact add_pos_of_nonneg_of_pos (hA.isPSD.2 v₁) (hB.2 v₂ hv₂)
  · exact add_pos_of_pos_of_nonneg (hA.2 v₁ hv₁) (hB.isPSD.2 v₂)

lemma loewner_matDirectSum {d₁ d₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ} {B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : A₁ ≼ₗ A₂) (hB : B₁ ≼ₗ B₂) :
    (A₁ ⊕ₘ B₁) ≼ₗ (A₂ ⊕ₘ B₂) := by
  rw [LoewnerLE, ← matDirectSum_sub]
  exact isPSD_matDirectSum hA hB

/-! ## 2. Basis-Independent Spectral Functional Calculus and `matPosRpow` -/

lemma eigenvectorUnitary_mul_conj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2

lemma conj_mul_eigenvectorUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2

lemma spectral_decomp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = A := by
  have h := hA.spectral_theorem.symm
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma IsPSD.eigenvalues_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (i : Fin d) : 0 ≤ hA.1.eigenvalues i := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  let v : Fin d → ℂ := U *ᵥ Pi.single i 1
  have hv := hA.2 v
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    dsimp [v]; rw [mulVec_mulVec, conj_mul_eigenvectorUnitary hA.1, one_mulVec]
  have hqv : vecQuad A v = (hA.1.eigenvalues i : ℂ) := by
    conv_lhs => rw [← spectral_decomp hA.1]
    rw [vecQuad_conj, hUv, vecQuad_stdBasis, diagonal_apply_eq]
  rw [hqv, Complex.ofReal_re] at hv
  exact hv

lemma IsPD.eigenvalues_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (i : Fin d) : 0 < hA.1.eigenvalues i := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  let v : Fin d → ℂ := U *ᵥ Pi.single i 1
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    dsimp [v]; rw [mulVec_mulVec, conj_mul_eigenvectorUnitary hA.1, one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, mulVec_zero] at hUv
    have hi := congrFun hUv i; simp at hi
  have hv := hA.2 v hv_ne
  have hqv : vecQuad A v = (hA.1.eigenvalues i : ℂ) := by
    conv_lhs => rw [← spectral_decomp hA.1]
    rw [vecQuad_conj, hUv, vecQuad_stdBasis, diagonal_apply_eq]
  rw [hqv, Complex.ofReal_re] at hv
  exact hv

/-- Real-valued spectral functional calculus `f(A) = U diag(f(λ_i)) Uᴴ` on Hermitian matrices. -/
def matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma isHermitian_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (matCFC hA f).IsHermitian := by
  simp only [matCFC, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  simp [RCLike.star_def]

lemma matCFC_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun x => x) = A :=
  spectral_decomp hA

lemma matCFC_const_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun _ => 1) = 1 := by
  simp only [matCFC, Complex.ofReal_one, diagonal_one, Matrix.mul_one,
    eigenvectorUnitary_mul_conj]

lemma matCFC_const_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun _ => 0) = 0 := by
  simp [matCFC]

lemma matCFC_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matCFC hA f * matCFC hA g = matCFC hA (fun x => f x * g x) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let Df := Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
  let Dg := Matrix.diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ))
  change (U * Df * Uᴴ) * (U * Dg * Uᴴ) = _
  have hassoc : (U * Df * Uᴴ) * (U * Dg * Uᴴ) = U * (Df * (Uᴴ * U) * Dg) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, conj_mul_eigenvectorUnitary hA, Matrix.mul_one]
  dsimp [Df, Dg, matCFC]
  rw [Matrix.diagonal_mul_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

lemma matCFC_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matCFC hA f + matCFC hA g = matCFC hA (fun x => f x + g x) := by
  unfold matCFC
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

lemma matCFC_sub {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matCFC hA f - matCFC hA g = matCFC hA (fun x => f x - g x) := by
  unfold matCFC
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

lemma matCFC_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (matCFC hA f) = ∑ i : Fin d, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold matCFC
  rw [Matrix.trace_mul_cycle, conj_mul_eigenvectorUnitary, Matrix.one_mul,
    Matrix.trace_diagonal]

lemma isPSD_diagonal_real {d : ℕ} {ev : Fin d → ℝ} (hev : ∀ i : Fin d, 0 ≤ ev i) :
    IsPSD (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ))) := by
  refine ⟨?_, fun v => ?_⟩
  · simp only [IsHermitian, diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun i => by simp [RCLike.star_def])
  · have hq : (vecQuad (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ))) v).re =
        ∑ i : Fin d, ev i * Complex.normSq (v i) := by
      unfold vecQuad
      simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (starRingEnd ℂ) (v i) * (((ev i : ℝ) : ℂ) * v i) =
          ((ev i : ℝ) : ℂ) * ((v i) * (starRingEnd ℂ) (v i)) := by ring
      rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hev i) (Complex.normSq_nonneg _)

lemma isPD_diagonal_real {d : ℕ} {ev : Fin d → ℝ} (hev : ∀ i : Fin d, 0 < ev i) :
    IsPD (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ))) := by
  refine ⟨(isPSD_diagonal_real (fun i => le_of_lt (hev i))).1, fun v hv => ?_⟩
  have hq : (vecQuad (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ))) v).re =
      ∑ i : Fin d, ev i * Complex.normSq (v i) := by
    unfold vecQuad
    simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (starRingEnd ℂ) (v i) * (((ev i : ℝ) : ℂ) * v i) =
        ((ev i : ℝ) : ℂ) * ((v i) * (starRingEnd ℂ) (v i)) := by ring
    rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.ofReal_re]
  rw [hq]
  have ⟨i₀, hi₀⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hev i)) (Complex.normSq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hev i₀) (Complex.normSq_pos.mpr hi₀)⟩

lemma IsPD.conj_of_ker_trivial {d₁ d₂ : ℕ} {ρ : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hρ : IsPD ρ) (M : Matrix (Fin d₂) (Fin d₁) ℂ)
    (hker : ∀ v : Fin d₂ → ℂ, Mᴴ *ᵥ v = 0 → v = 0) :
    IsPD (M * ρ * Mᴴ) := by
  refine ⟨(hρ.isPSD.conj M).1, fun v hv => ?_⟩
  rw [vecQuad_conj]
  exact hρ.2 (Mᴴ *ᵥ v) (fun h0 => hv (hker v h0))

lemma isPSD_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 ≤ f (hA.eigenvalues i)) :
    IsPSD (matCFC hA f) :=
  (isPSD_diagonal_real hf).conj _

lemma isPD_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 < f (hA.eigenvalues i)) :
    IsPD (matCFC hA f) := by
  refine (isPD_diagonal_real hf).conj_of_ker_trivial _ fun v hv => ?_
  have h1 := congrArg ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ ·) hv
  rw [mulVec_mulVec, eigenvectorUnitary_mul_conj hA, one_mulVec, mulVec_zero] at h1
  exact h1

/-- Basis-independent characterization: ANY unitary diagonalization `A = V diag(ev) Vᴴ`
    computes `matCFC hA f`. -/
theorem matCFC_eq_of_unitary_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (V : Matrix (Fin d) (Fin d) ℂ)
    (hVV : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1)
    (ev : Fin d → ℝ)
    (hdiag : A = V * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ)
    (f : ℝ → ℝ) :
    matCFC hA f = V * Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * Vᴴ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let W : Matrix (Fin d) (Fin d) ℂ := Vᴴ * U
  let Dev := Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ))
  let Deig := Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ))
  have hinter : Dev * W = W * Deig := by
    have h1 : Vᴴ * A * U = Dev * W := by
      conv_lhs => rw [hdiag]
      calc
        Vᴴ * (V * Dev * Vᴴ) * U = (Vᴴ * V) * Dev * (Vᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Dev * W := by rw [hVhV, Matrix.one_mul]
    have h2 : Vᴴ * A * U = W * Deig := by
      conv_lhs => rw [← spectral_decomp hA]
      calc
        Vᴴ * (U * Deig * Uᴴ) * U = (Vᴴ * U) * Deig * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = W * Deig := by rw [conj_mul_eigenvectorUnitary hA, Matrix.mul_one]
    exact h1.symm.trans h2
  let Dfev := Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ))
  let Dfeig := Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ))
  have hf_inter : Dfev * W = W * Dfeig := by
    ext i j
    simp only [Dfev, Dfeig, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hwij : W i j = 0
    · rw [hwij, mul_zero, zero_mul]
    · have hij := congrFun (congrFun hinter i) j
      simp only [Dev, Deig, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have heq_c : ((ev i : ℝ) : ℂ) = ((hA.eigenvalues j : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hwij
        rw [hij, mul_comm]
      have heq_r : ev i = hA.eigenvalues j := Complex.ofReal_injective heq_c
      rw [heq_r, mul_comm]
  change U * Dfeig * Uᴴ = V * Dfev * Vᴴ
  calc
    U * Dfeig * Uᴴ = (V * Vᴴ) * U * Dfeig * Uᴴ := by rw [hVV, Matrix.one_mul]
    _ = V * (W * Dfeig) * Uᴴ := by simp only [W, Matrix.mul_assoc]
    _ = V * (Dfev * (Vᴴ * U)) * Uᴴ := by rw [← hf_inter]
    _ = V * Dfev * Vᴴ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = V * Dfev * Vᴴ := by rw [eigenvectorUnitary_mul_conj hA, Matrix.mul_one]

/-- Support-restricted real matrix power `matPosRpow A s`: applies `t ↦ if 0 < t then t ^ s else 0`
    to the eigenvalues of Hermitian `A` (and `0` if `A` is not Hermitian). -/
def matPosRpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if hA : A.IsHermitian then
    matCFC hA (fun t => if 0 < t then t ^ s else 0)
  else 0

lemma matPosRpow_eq_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (s : ℝ) :
    matPosRpow A s = matCFC hA (fun t => if 0 < t then t ^ s else 0) := by
  classical
  simp [matPosRpow, hA]

lemma isHermitian_matPosRpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    (matPosRpow A s).IsHermitian := by
  classical
  by_cases hA : A.IsHermitian
  · rw [matPosRpow_eq_matCFC hA]; exact isHermitian_matCFC hA _
  · simp [matPosRpow, hA, isHermitian_zero]

lemma isPSD_matPosRpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    IsPSD (matPosRpow A s) := by
  classical
  by_cases hA : A.IsHermitian
  · rw [matPosRpow_eq_matCFC hA]
    refine isPSD_matCFC hA fun i => ?_
    by_cases hpos : 0 < hA.eigenvalues i
    · simp only [hpos, ↓reduceIte]; exact Real.rpow_nonneg (le_of_lt hpos) s
    · simp [hpos]
  · simp [matPosRpow, hA, isPSD_zero]

lemma isPD_matPosRpow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (s : ℝ) : IsPD (matPosRpow A s) := by
  rw [matPosRpow_eq_matCFC hA.1]
  refine isPD_matCFC hA.1 fun i => ?_
  have hpos := hA.eigenvalues_pos i
  simp only [hpos, ↓reduceIte]
  exact Real.rpow_pos_of_pos hpos s

lemma matPosRpow_eq_of_unitary_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (V : Matrix (Fin d) (Fin d) ℂ)
    (hVV : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1)
    (ev : Fin d → ℝ)
    (hdiag : A = V * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ) (s : ℝ) :
    matPosRpow A s =
      V * Matrix.diagonal (fun i => ((if 0 < ev i then (ev i) ^ s else 0 : ℝ) : ℂ)) * Vᴴ := by
  rw [matPosRpow_eq_matCFC hA]
  exact matCFC_eq_of_unitary_diag hA V hVV hVhV ev hdiag _

lemma matPosRpow_zero_of_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matPosRpow A 0 = 1 := by
  rw [matPosRpow_eq_matCFC hA.1]
  have hcongr : matCFC hA.1 (fun t => if 0 < t then t ^ (0 : ℝ) else 0) =
      matCFC hA.1 (fun _ => 1) := by
    unfold matCFC
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [hA.eigenvalues_pos i]
    · simp [diagonal_apply_ne _ hij]
  rw [hcongr, matCFC_const_one]

lemma matPosRpow_one_of_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    matPosRpow A 1 = A := by
  rw [matPosRpow_eq_matCFC hA.1]
  have hcongr : matCFC hA.1 (fun t => if 0 < t then t ^ (1 : ℝ) else 0) =
      matCFC hA.1 (fun t => t) := by
    unfold matCFC
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      by_cases hp : 0 < hA.1.eigenvalues i
      · simp [hp]
      · have hz : hA.1.eigenvalues i = 0 :=
          le_antisymm (not_lt.mp hp) (hA.eigenvalues_nonneg i)
        simp [hz]
    · simp [diagonal_apply_ne _ hij]
  rw [hcongr, matCFC_id]

lemma matPosRpow_one_mat (d : ℕ) (s : ℝ) :
    matPosRpow (1 : Matrix (Fin d) (Fin d) ℂ) s = 1 := by
  have hdiag : (1 : Matrix (Fin d) (Fin d) ℂ) =
      1 * Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simp
  rw [matPosRpow_eq_of_unitary_diag isHermitian_one 1 (by simp) (by simp) (fun _ => 1) hdiag s]
  simp

lemma matPosRpow_add_of_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p q : ℝ) :
    matPosRpow A p * matPosRpow A q = matPosRpow A (p + q) := by
  rw [matPosRpow_eq_matCFC hA.1, matPosRpow_eq_matCFC hA.1, matPosRpow_eq_matCFC hA.1,
    matCFC_mul]
  unfold matCFC
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    have hpos := hA.eigenvalues_pos i
    simp only [diagonal_apply_eq, hpos, ↓reduceIte, Real.rpow_add hpos p q]
  · simp [diagonal_apply_ne _ hij]

lemma matPosRpow_add_of_hermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (p q : ℝ) :
    matPosRpow A p * matPosRpow A q = matPosRpow A (p + q) := by
  rw [matPosRpow_eq_matCFC hA, matPosRpow_eq_matCFC hA, matPosRpow_eq_matCFC hA, matCFC_mul]
  unfold matCFC
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq]
    by_cases hpos : 0 < hA.eigenvalues i
    · simp only [hpos, ↓reduceIte, Real.rpow_add hpos p q]
    · simp [hpos]
  · simp [diagonal_apply_ne _ hij]

lemma matPosRpow_neg_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p : ℝ) :
    matPosRpow A (-p) * matPosRpow A p = 1 := by
  rw [matPosRpow_add_of_isPD hA (-p) p, neg_add_cancel, matPosRpow_zero_of_isPD hA]

lemma self_mul_matPosRpow_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p : ℝ) :
    matPosRpow A p * matPosRpow A (-p) = 1 := by
  rw [matPosRpow_add_of_isPD hA p (-p), add_neg_cancel, matPosRpow_zero_of_isPD hA]

lemma matPosRpow_half_sq_of_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    matPosRpow A (1 / 2) * matPosRpow A (1 / 2) = A := by
  rw [matPosRpow_add_of_hermitian hA.1 (1 / 2) (1 / 2)]
  norm_num
  exact matPosRpow_one_of_isPSD hA

lemma matPosRpow_rpow_of_hermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (p q : ℝ) :
    matPosRpow (matPosRpow A p) q = matPosRpow A (p * q) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := eigenvectorUnitary_mul_conj hA
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hA
  have hAp : matPosRpow A p =
      U * Matrix.diagonal (fun i => ((if 0 < hA.eigenvalues i then (hA.eigenvalues i) ^ p else 0 : ℝ) : ℂ)) * Uᴴ := by
    rw [matPosRpow_eq_matCFC hA]; rfl
  rw [matPosRpow_eq_of_unitary_diag (isHermitian_matPosRpow A p) U hUU hUhU _ hAp q,
      matPosRpow_eq_matCFC hA]
  unfold matCFC
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq]
    by_cases hpos : 0 < hA.eigenvalues i
    · have hp_pos : 0 < (hA.eigenvalues i) ^ p := Real.rpow_pos_of_pos hpos p
      simp only [hpos, hp_pos, ↓reduceIte, Real.rpow_mul (le_of_lt hpos) p q]
    · simp [hpos]
  · simp [diagonal_apply_ne _ hij]

/-- Unitary covariance of `matPosRpow`: `matPosRpow (W * A * Wᴴ) s = W * matPosRpow A s * Wᴴ`. -/
theorem matPosRpow_unitary_conj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {W : Matrix (Fin d) (Fin d) ℂ}
    (hWW : W * Wᴴ = 1) (hWhW : Wᴴ * W = 1) (s : ℝ) :
    matPosRpow (W * A * Wᴴ) s = W * matPosRpow A s * Wᴴ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℂ := W * U
  have hVV : V * Vᴴ = 1 := by
    dsimp [V]
    rw [conjTranspose_mul]
    calc
      (W * U) * (Uᴴ * Wᴴ) = W * (U * Uᴴ) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [eigenvectorUnitary_mul_conj hA, Matrix.mul_one, hWW]
  have hVhV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [conjTranspose_mul]
    calc
      (Uᴴ * Wᴴ) * (W * U) = Uᴴ * (Wᴴ * W) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWhW, Matrix.mul_one, conj_mul_eigenvectorUnitary hA]
  have hWAH : (W * A * Wᴴ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, hA.eq]
  have hdiag : W * A * Wᴴ =
      V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [← spectral_decomp hA]
    dsimp [V]
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [matPosRpow_eq_of_unitary_diag hWAH V hVV hVhV hA.eigenvalues hdiag s,
      matPosRpow_eq_matCFC hA]
  dsimp [V, matCFC]
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- Positive scalar homogeneity of `matPosRpow`: `matPosRpow (c • A) s = c^s • matPosRpow A s` for `c > 0`. -/
theorem matPosRpow_smul_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    matPosRpow ((c : ℂ) • A) s = ((c ^ s : ℝ) : ℂ) • matPosRpow A s := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := eigenvectorUnitary_mul_conj hA
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hA
  have hcA : ((c : ℂ) • A).IsHermitian := by
    simp only [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]
  have hdiag : (c : ℂ) • A =
      U * Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [← spectral_decomp hA]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [matPosRpow_eq_of_unitary_diag hcA U hUU hUhU _ hdiag s, matPosRpow_eq_matCFC hA]
  unfold matCFC
  conv_rhs => rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    by_cases hp : 0 < hA.eigenvalues i
    · have hcp : 0 < c * hA.eigenvalues i := mul_pos hc hp
      simp only [hp, hcp, ↓reduceIte, ← Complex.ofReal_mul,
        Real.mul_rpow (le_of_lt hc) (le_of_lt hp)]
    · have hcp : ¬ 0 < c * hA.eigenvalues i := fun h =>
        hp ((mul_pos_iff_of_pos_left hc).mp h)
      simp [hp, hcp]
  · simp [diagonal_apply_ne _ hij]

/-- Direct-sum distributivity of `matPosRpow`: `(A ⊕ₘ B)^s = A^s ⊕ₘ B^s`. -/
theorem matPosRpow_matDirectSum {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (s : ℝ) :
    matPosRpow (A ⊕ₘ B) s = matPosRpow A s ⊕ₘ matPosRpow B s := by
  let UA : Matrix (Fin d₁) (Fin d₁) ℂ := hA.eigenvectorUnitary
  let UB : Matrix (Fin d₂) (Fin d₂) ℂ := hB.eigenvectorUnitary
  let V : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ := UA ⊕ₘ UB
  have hVV : V * Vᴴ = 1 := by
    dsimp [V]
    rw [matDirectSum_conjTranspose, matDirectSum_mul, eigenvectorUnitary_mul_conj hA,
      eigenvectorUnitary_mul_conj hB, matDirectSum_one]
  have hVhV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [matDirectSum_conjTranspose, matDirectSum_mul, conj_mul_eigenvectorUnitary hA,
      conj_mul_eigenvectorUnitary hB, matDirectSum_one]
  let ev : Fin (d₁ + d₂) → ℝ := fun p =>
    Sum.elim hA.eigenvalues hB.eigenvalues (finSumFinEquiv.symm p)
  have hdiag : A ⊕ₘ B = V * Matrix.diagonal (fun p => ((ev p : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [← spectral_decomp hA, ← spectral_decomp hB]
    dsimp [V]
    rw [matDirectSum_conjTranspose, ← matDirectSum_mul, ← matDirectSum_mul]
    congr 2
    rw [matDirectSum_diagonal]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    dsimp only [ev]
    cases finSumFinEquiv.symm p <;> rfl
  rw [matPosRpow_eq_of_unitary_diag (isHermitian_matDirectSum hA hB) V hVV hVhV ev hdiag s,
      matPosRpow_eq_matCFC hA, matPosRpow_eq_matCFC hB]
  dsimp [V, matCFC]
  rw [matDirectSum_conjTranspose, ← matDirectSum_mul, ← matDirectSum_mul]
  congr 2
  rw [matDirectSum_diagonal]
  refine congrArg Matrix.diagonal (funext fun p => ?_)
  have haux : ∀ x : Fin d₁ ⊕ Fin d₂,
      ((if 0 < Sum.elim hA.eigenvalues hB.eigenvalues x then
          (Sum.elim hA.eigenvalues hB.eigenvalues x) ^ s else 0 : ℝ) : ℂ) =
      Sum.elim (fun i => ((if 0 < hA.eigenvalues i then (hA.eigenvalues i) ^ s else 0 : ℝ) : ℂ))
               (fun j => ((if 0 < hB.eigenvalues j then (hB.eigenvalues j) ^ s else 0 : ℝ) : ℂ)) x := by
    rintro (i | j) <;> rfl
  exact haux (finSumFinEquiv.symm p)

/-- Kronecker tensor multiplicativity of `matPosRpow` for Hermitian matrices with nonnegative spectrum
    (or general Hermitian matrices when eigenvalues are nonnegative): `(A ⊗ₘ B)^s = A^s ⊗ₘ B^s`. -/
theorem matPosRpow_matTensor {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (s : ℝ) :
    matPosRpow (A ⊗ₘ B) s = matPosRpow A s ⊗ₘ matPosRpow B s := by
  let UA : Matrix (Fin d₁) (Fin d₁) ℂ := hA.1.eigenvectorUnitary
  let UB : Matrix (Fin d₂) (Fin d₂) ℂ := hB.1.eigenvectorUnitary
  let V : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := UA ⊗ₘ UB
  have hVV : V * Vᴴ = 1 := by
    dsimp [V]
    rw [matTensor_conjTranspose, matTensor_mul, eigenvectorUnitary_mul_conj hA.1,
      eigenvectorUnitary_mul_conj hB.1, matTensor_one]
  have hVhV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [matTensor_conjTranspose, matTensor_mul, conj_mul_eigenvectorUnitary hA.1,
      conj_mul_eigenvectorUnitary hB.1, matTensor_one]
  let ev : Fin (d₁ * d₂) → ℝ := fun p =>
    hA.1.eigenvalues (finProdFinEquiv.symm p).1 * hB.1.eigenvalues (finProdFinEquiv.symm p).2
  have hdiag_ten : ∀ (f₁ : Fin d₁ → ℂ) (f₂ : Fin d₂ → ℂ),
      Matrix.diagonal f₁ ⊗ₘ Matrix.diagonal f₂ =
        Matrix.diagonal (fun p => f₁ (finProdFinEquiv.symm p).1 * f₂ (finProdFinEquiv.symm p).2) := by
    intro f₁ f₂
    ext p q
    rw [matTensor_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [diagonal_apply_ne _ hpq]
      have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
        fun h => hpq (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
      · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
          fun h => hne (Prod.ext h1 h)
        rw [diagonal_apply_ne _ h2, mul_zero]
      · rw [diagonal_apply_ne _ h1, zero_mul]
  have hdiag : A ⊗ₘ B = V * Matrix.diagonal (fun p => ((ev p : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [← spectral_decomp hA.1, ← spectral_decomp hB.1]
    dsimp [V]
    rw [matTensor_conjTranspose, ← matTensor_mul, ← matTensor_mul, hdiag_ten]
    congr 2; ext p q
    by_cases hpq : p = q
    · subst hpq; simp [ev]
    · simp [diagonal_apply_ne _ hpq]
  rw [matPosRpow_eq_of_unitary_diag (isHermitian_matTensor hA.1 hB.1) V hVV hVhV ev hdiag s,
      matPosRpow_eq_matCFC hA.1, matPosRpow_eq_matCFC hB.1]
  dsimp [V, matCFC]
  rw [matTensor_conjTranspose, ← matTensor_mul, ← matTensor_mul, hdiag_ten]
  congr 2; ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [diagonal_apply_eq, ev]
    let a := hA.1.eigenvalues (finProdFinEquiv.symm p).1
    let b := hB.1.eigenvalues (finProdFinEquiv.symm p).2
    have ha : 0 ≤ a := hA.eigenvalues_nonneg _
    have hb : 0 ≤ b := hB.eigenvalues_nonneg _
    change ((if 0 < a * b then (a * b) ^ s else 0 : ℝ) : ℂ) =
      ((if 0 < a then a ^ s else 0 : ℝ) : ℂ) * ((if 0 < b then b ^ s else 0 : ℝ) : ℂ)
    by_cases hap : 0 < a
    · by_cases hbp : 0 < b
      · have hab : 0 < a * b := mul_pos hap hbp
        simp only [hap, hbp, hab, ↓reduceIte, ← Complex.ofReal_mul, Real.mul_rpow ha hb]
      · have hb0 : b = 0 := le_antisymm (not_lt.mp hbp) hb
        simp [hb0]
    · have ha0 : a = 0 := le_antisymm (not_lt.mp hap) ha
      simp [ha0]
  · simp [diagonal_apply_ne _ hpq]

lemma isPSD_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊗ₘ B) := by
  let S := matPosRpow A (1 / 2)
  have hSH : S.IsHermitian := isHermitian_matPosRpow A (1 / 2)
  have hS2 : S * S = A := matPosRpow_half_sq_of_isPSD hA
  have hfac : A ⊗ₘ B =
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) *
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ := by
    rw [matTensor_conjTranspose, hSH.eq, conjTranspose_one, matTensor_mul, matTensor_mul]
    simp [hS2]
  rw [hfac]
  exact (isPSD_one_matTensor hB).conj _

lemma isPSD_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    ∀ n : ℕ, IsPSD (matTensorPow A n)
  | 0 => isPSD_one 1
  | n + 1 => isPSD_matTensor (isPSD_matTensorPow hA n) hA

lemma matPosRpow_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (s : ℝ) :
    ∀ n : ℕ, matPosRpow (matTensorPow A n) s = matTensorPow (matPosRpow A s) n
  | 0 => matPosRpow_one_mat 1 s
  | n + 1 => by
    change matPosRpow (matTensorPow A n ⊗ₘ A) s = matTensorPow (matPosRpow A s) n ⊗ₘ matPosRpow A s
    rw [matPosRpow_matTensor (isPSD_matTensorPow hA n) hA s, matPosRpow_matTensorPow hA s n]

/-! ## 3. Full Loewner–Heinz Operator Monotonicity Theorem (`0 < r ≤ 1`) -/

lemma vecQuad_im_zero_of_hermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (v : Fin d → ℂ) : (vecQuad A v).im = 0 := by
  have hconj : star (vecQuad A v) = vecQuad A v := by
    unfold vecQuad
    simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij := congrFun (congrFun hA.eq i) j
    simp only [conjTranspose_apply] at hij
    rw [← hij, star_star]
    ring
  have him := congrArg Complex.im hconj
  rw [RCLike.star_def, Complex.conj_im] at him
  linarith

lemma LoewnerLE.conj {d₁ d₂ : ℕ} {A B : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hAB : A ≼ₗ B) (M : Matrix (Fin d₂) (Fin d₁) ℂ) :
    M * A * Mᴴ ≼ₗ M * B * Mᴴ := by
  have hsub : M * B * Mᴴ - M * A * Mᴴ = M * (B - A) * Mᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [LoewnerLE, hsub]
  exact IsPSD.conj hAB M

lemma isPD_conj_hermitian_inv {d : ℕ} {S S_inv B : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.IsHermitian) (hinv : S_inv * S = 1) (hB : IsPD B) :
    IsPD (S * B * S) := by
  have hrewrite : S * B * S = S * B * Sᴴ := by rw [hS.eq]
  rw [hrewrite]
  refine hB.conj_of_ker_trivial S fun v hv => ?_
  rw [hS.eq] at hv
  have h1 := congrArg (S_inv *ᵥ ·) hv
  rw [mulVec_mulVec, hinv, one_mulVec, mulVec_zero] at h1
  exact h1

lemma isPD_one_matTensor {d₁ d₂ : ℕ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hB : IsPD B) : IsPD ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) := by
  refine ⟨isHermitian_matTensor isHermitian_one hB.1, fun v hv => ?_⟩
  have hq : vecQuad ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) v =
      ∑ i : Fin d₁, vecQuad B (fun j => v (finProdFinEquiv (i, j))) := by
    simp only [vecQuad, mulVec, dotProduct, matTensor_apply, Matrix.one_apply, Pi.star_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j' _ => by simp [hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hq, Complex.re_sum]
  have ⟨p₀, hp₀⟩ : ∃ p : Fin (d₁ * d₂), v p ≠ 0 := Function.ne_iff.mp hv
  let i₀ := (finProdFinEquiv.symm p₀).1
  let j₀ := (finProdFinEquiv.symm p₀).2
  have hvi₀ : (fun j => v (finProdFinEquiv (i₀, j))) ≠ 0 := by
    intro h0
    have hj := congrFun h0 j₀
    have hp_eq : finProdFinEquiv (i₀, j₀) = p₀ := finProdFinEquiv.apply_symm_apply p₀
    rw [hp_eq] at hj
    exact hp₀ hj
  exact Finset.sum_pos' (fun i _ => hB.isPSD.2 _)
    ⟨i₀, Finset.mem_univ i₀, hB.2 _ hvi₀⟩

lemma isPD_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPD A) (hB : IsPD B) :
    IsPD (A ⊗ₘ B) := by
  let S := matPosRpow A (1 / 2)
  let Sinv := matPosRpow A (-(1 / 2))
  have hSH : (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)).IsHermitian :=
    isHermitian_matTensor (isHermitian_matPosRpow A _) isHermitian_one
  have hinv : (Sinv ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * (S ⊗ₘ 1) = 1 := by
    rw [matTensor_mul, matPosRpow_neg_mul_self hA (1 / 2), Matrix.mul_one, matTensor_one]
  have hfac : A ⊗ₘ B =
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) *
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
    rw [matTensor_mul, matTensor_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [show S * S = A from matPosRpow_half_sq_of_isPSD hA.isPSD]
  rw [hfac]
  exact isPD_conj_hermitian_inv hSH hinv (isPD_one_matTensor hB)

lemma isPD_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    ∀ n : ℕ, IsPD (matTensorPow A n)
  | 0 => isPD_one 1
  | n + 1 => isPD_matTensor (isPD_matTensorPow hA n) hA

/-- Helper: eigenvector column `v_i = U *ᵥ e_i` satisfies `H *ᵥ v_i = λ_i • v_i`,
    `Re (v_iᴴ v_i) = 1`, and `v_i ≠ 0`. -/
lemma hermitian_eigenvector_col_props {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (i : Fin d) :
    let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    let v : Fin d → ℂ := U *ᵥ Pi.single i 1
    H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v ∧
    (vecQuad 1 v).re = 1 ∧
    v ≠ 0 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let v : Fin d → ℂ := U *ᵥ Pi.single i 1
  have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hH
  have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
    dsimp [v]; rw [mulVec_mulVec, hUhU, one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, mulVec_zero] at hUv
    have hi := congrFun hUv i; simp at hi
  have hv_norm : (vecQuad 1 v).re = 1 := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * 1 * Uᴴ := by
      rw [Matrix.mul_one, eigenvectorUnitary_mul_conj hH]
    conv_lhs => rw [h1]
    rw [vecQuad_conj, hUv, vecQuad_stdBasis, Matrix.one_apply_eq, Complex.one_re]
  have hHv : H *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
    conv_lhs => rw [← spectral_decomp hH]
    calc
      (U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ) *ᵥ v
          = U *ᵥ (Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ v)) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
            rw [hUv]
            have hdiag_single :
                Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *ᵥ Pi.single i 1 =
                  ((hH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1 := by
              ext j
              by_cases hji : j = i
              · subst hji; simp [mulVec_diagonal]
              · simp [mulVec_diagonal, Pi.single_eq_of_ne hji]
            rw [hdiag_single, mulVec_smul]
  exact ⟨hHv, hv_norm, hv_ne⟩

/-- Operator inversion is antitone on `IsPD`: `0 ≺ A ≼ₗ B ⟹ B⁻¹ ≼ₗ A⁻¹`. -/
theorem loewner_inv_antitone {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) :
    matPosRpow B (-1) ≼ₗ matPosRpow A (-1) := by
  let Ah := matPosRpow A (1 / 2)
  let Aih := matPosRpow A (-(1 / 2))
  have hAihH : Aih.IsHermitian := isHermitian_matPosRpow A _
  let C := Aih * B * Aih
  have hC : IsPD C := isPD_conj_hermitian_inv hAihH (self_mul_matPosRpow_neg hA (1 / 2)) hB
  have h1_le_C : (1 : Matrix (Fin d) (Fin d) ℂ) ≼ₗ C := by
    have hconj := hAB.conj Aih
    have hAA : Aih * A * Aihᴴ = 1 := by
      rw [hAihH.eq]
      calc
        Aih * A * Aih = Aih * (Ah * Ah) * Aih := by rw [matPosRpow_half_sq_of_isPSD hA.isPSD]
        _ = (Aih * Ah) * (Ah * Aih) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [matPosRpow_neg_mul_self hA (1 / 2), self_mul_matPosRpow_neg hA (1 / 2),
              Matrix.mul_one]
    have hBB : Aih * B * Aihᴴ = C := by rw [hAihH.eq]
    rwa [hAA, hBB] at hconj
  have hCinv_le_1 : matPosRpow C (-1) ≼ₗ 1 := by
    have heig_ge1 : ∀ i : Fin d, 1 ≤ hC.1.eigenvalues i := by
      intro i
      rcases hermitian_eigenvector_col_props hC.1 i with ⟨hCv, hv_norm, _⟩
      let v : Fin d → ℂ := (hC.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i 1
      have hv_C : (vecQuad C v).re = hC.1.eigenvalues i := by
        change (star v ⬝ᵥ (C *ᵥ v)).re = _
        rw [hCv, dotProduct_smul, smul_eq_mul]
        have h1 : star v ⬝ᵥ v = vecQuad 1 v := by simp [vecQuad]
        rw [h1]
        have h1im : (vecQuad 1 v).im = 0 := vecQuad_im_zero_of_hermitian isHermitian_one v
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hv_norm, h1im]
        ring
      have hsub := h1_le_C.2 v
      rw [vecQuad_sub, Complex.sub_re, hv_C, hv_norm] at hsub
      linarith
    have hdiff : (1 : Matrix (Fin d) (Fin d) ℂ) - matPosRpow C (-1) =
        matCFC hC.1 (fun x => 1 - (if 0 < x then x ^ (-1 : ℝ) else 0)) := by
      rw [← matCFC_const_one hC.1, matPosRpow_eq_matCFC hC.1, matCFC_sub]
    rw [LoewnerLE, hdiff]
    refine isPSD_matCFC hC.1 fun i => ?_
    have hpos := hC.eigenvalues_pos i
    simp only [hpos, ↓reduceIte, Real.rpow_neg_one]
    have hinv_le : (hC.1.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (heig_ge1 i)
    linarith
  have hconj2 := hCinv_le_1.conj Aih
  have hBinv : Aih * matPosRpow C (-1) * Aihᴴ = matPosRpow B (-1) := by
    rw [hAihH.eq]
    have hAihAh : Aih * Ah = 1 := matPosRpow_neg_mul_self hA (1 / 2)
    have hAhAih : Ah * Aih = 1 := self_mul_matPosRpow_neg hA (1 / 2)
    have hmulB : (Aih * matPosRpow C (-1) * Aih) * B = 1 := by
      have hBC : Ah * C * Ah = B := by
        calc
          Ah * (Aih * B * Aih) * Ah = (Ah * Aih) * B * (Aih * Ah) := by simp only [Matrix.mul_assoc]
          _ = B := by rw [hAhAih, hAihAh, Matrix.one_mul, Matrix.mul_one]
      have hCinvC : matPosRpow C (-1) * C = 1 := by
        simpa [matPosRpow_one_of_isPSD hC.isPSD] using matPosRpow_neg_mul_self hC 1
      calc
        (Aih * matPosRpow C (-1) * Aih) * B
            = (Aih * matPosRpow C (-1) * Aih) * (Ah * C * Ah) := by rw [hBC]
        _ = Aih * ((matPosRpow C (-1) * ((Aih * Ah) * C)) * Ah) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAihAh, Matrix.one_mul, hCinvC, Matrix.one_mul, hAihAh]
    have hBBinv : B * matPosRpow B (-1) = 1 := by
      simpa [matPosRpow_one_of_isPSD hB.isPSD] using self_mul_matPosRpow_neg hB 1
    calc
      Aih * matPosRpow C (-1) * Aih
          = (Aih * matPosRpow C (-1) * Aih) * (B * matPosRpow B (-1)) := by
            rw [hBBinv, Matrix.mul_one]
      _ = ((Aih * matPosRpow C (-1) * Aih) * B) * matPosRpow B (-1) := by
            simp only [Matrix.mul_assoc]
      _ = matPosRpow B (-1) := by rw [hmulB, Matrix.one_mul]
  have hAinv : Aih * 1 * Aihᴴ = matPosRpow A (-1) := by
    rw [Matrix.mul_one, hAihH.eq]
    dsimp [Aih]
    rw [matPosRpow_add_of_isPD hA (-(1 / 2)) (-(1 / 2))]
    norm_num
  rwa [hBinv, hAinv] at hconj2

/-- Operator square root is monotone on `IsPD`: `0 ≺ A ≼ₗ B ⟹ A^{1/2} ≼ₗ B^{1/2}`. -/
theorem loewner_sqrt_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) :
    matPosRpow A (1 / 2) ≼ₗ matPosRpow B (1 / 2) := by
  let Sa := matPosRpow A (1 / 2)
  let Sb := matPosRpow B (1 / 2)
  have hSa : IsPD Sa := isPD_matPosRpow hA (1 / 2)
  have hSb : IsPD Sb := isPD_matPosRpow hB (1 / 2)
  let D := Sb - Sa
  have hDH : D.IsHermitian := hSb.1.sub hSa.1
  rw [LoewnerLE]
  change IsPSD D
  rw [← matCFC_id hDH]
  refine isPSD_matCFC hDH fun i => ?_
  rcases hermitian_eigenvector_col_props hDH i with ⟨hDv, _, hv_ne⟩
  let v : Fin d → ℂ := (hDH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i 1
  have hSyl : B - A = Sb * D + D * Sa := by
    have hA2 : Sa * Sa = A := matPosRpow_half_sq_of_isPSD hA.isPSD
    have hB2 : Sb * Sb = B := matPosRpow_half_sq_of_isPSD hB.isPSD
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, hA2, hB2]
    abel
  have h1 : vecQuad (Sb * D) v = ((hDH.eigenvalues i : ℝ) : ℂ) * vecQuad Sb v := by
    unfold vecQuad
    rw [← mulVec_mulVec]
    change star v ⬝ᵥ (Sb *ᵥ (D *ᵥ v)) = _
    rw [hDv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : vecQuad (D * Sa) v = ((hDH.eigenvalues i : ℝ) : ℂ) * vecQuad Sa v := by
    have hstarD : star v ᵥ* D = ((hDH.eigenvalues i : ℝ) : ℂ) • star v := by
      have hstar_eq : star v ᵥ* D = star (Dᴴ *ᵥ v) := by
        ext j
        simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hstar_eq, hDH.eq]
      change star (D *ᵥ v) = _
      rw [hDv, star_smul, RCLike.star_def, Complex.conj_ofReal]
    unfold vecQuad
    rw [← mulVec_mulVec, dotProduct_mulVec, hstarD, smul_dotProduct, smul_eq_mul]
  have hq : vecQuad (B - A) v =
      ((hDH.eigenvalues i : ℝ) : ℂ) * (vecQuad Sb v + vecQuad Sa v) := by
    rw [hSyl, vecQuad_add, h1, h2, mul_add]
  have hre := congrArg Complex.re hq
  have him_sum : (vecQuad Sb v + vecQuad Sa v).im = 0 := by
    rw [Complex.add_im, vecQuad_im_zero_of_hermitian hSb.1 v,
      vecQuad_im_zero_of_hermitian hSa.1 v, add_zero]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him_sum, mul_zero, sub_zero,
    Complex.add_re] at hre
  have hsum_pos : 0 < (vecQuad Sb v).re + (vecQuad Sa v).re :=
    add_pos (hSb.2 v hv_ne) (hSa.2 v hv_ne)
  have hnonneg : 0 ≤ (vecQuad (B - A) v).re := hAB.2 v
  rw [hre] at hnonneg
  exact nonneg_of_mul_nonneg_left hnonneg hsum_pos

/-- **Pedersen's Midpoint Convexity Lemma**:
    For fixed `0 ≺ A, B`, if `A^p ≼ₗ B^p` and `A^q ≼ₗ B^q`, then `A^{(p+q)/2} ≼ₗ B^{(p+q)/2}`! -/
lemma loewner_matPosRpow_midpoint {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) {p q : ℝ}
    (hp : matPosRpow A p ≼ₗ matPosRpow B p)
    (hq : matPosRpow A q ≼ₗ matPosRpow B q) :
    matPosRpow A ((p + q) / 2) ≼ₗ matPosRpow B ((p + q) / 2) := by
  let r : ℝ := (p + q) / 2
  -- Step 1: `A^{p/2} B^{-p} A^{p/2} ≼ₗ 1`
  have hBp_inv_le_Ap_inv : matPosRpow B (-p) ≼ₗ matPosRpow A (-p) := by
    have hinv := loewner_inv_antitone (isPD_matPosRpow hA p) (isPD_matPosRpow hB p) hp
    rw [matPosRpow_rpow_of_hermitian hA.1 p (-1),
        matPosRpow_rpow_of_hermitian hB.1 p (-1)] at hinv
    simpa using hinv
  have hAp2_H : (matPosRpow A (p / 2)).IsHermitian := isHermitian_matPosRpow A (p / 2)
  have hcontr_p : matPosRpow A (p / 2) * matPosRpow B (-p) * matPosRpow A (p / 2) ≼ₗ 1 := by
    have hc := hBp_inv_le_Ap_inv.conj (matPosRpow A (p / 2))
    rw [hAp2_H.eq] at hc
    have hrhs : matPosRpow A (p / 2) * matPosRpow A (-p) * matPosRpow A (p / 2) = 1 := by
      rw [matPosRpow_add_of_isPD hA (p / 2) (-p), matPosRpow_add_of_isPD hA (p / 2 + -p) (p / 2)]
      have hz : p / 2 + -p + p / 2 = 0 := by ring
      rw [hz, matPosRpow_zero_of_isPD hA]
    rwa [hrhs] at hc
  -- Step 2: Show every eigenvalue `λ_i` of `X = B^{-r/2} A^r B^{-r/2}` is `≤ 1`!
  let Br2 := matPosRpow B (r / 2)
  let Bir2 := matPosRpow B (-(r / 2))
  have hBr2_H : Br2.IsHermitian := isHermitian_matPosRpow B (r / 2)
  have hBir2_H : Bir2.IsHermitian := isHermitian_matPosRpow B (-(r / 2))
  let X := Bir2 * matPosRpow A r * Bir2
  have hX : IsPD X :=
    isPD_conj_hermitian_inv hBir2_H (self_mul_matPosRpow_neg hB (r / 2)) (isPD_matPosRpow hA r)
  have hX_le_1 : X ≼ₗ 1 := by
    have heig_le1 : ∀ i : Fin d, hX.1.eigenvalues i ≤ 1 := by
      intro i
      rcases hermitian_eigenvector_col_props hX.1 i with ⟨hXu, _, hu_ne⟩
      let u : Fin d → ℂ := (hX.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i 1
      let lam : ℝ := hX.1.eigenvalues i
      change X *ᵥ u = (lam : ℂ) • u at hXu
      change u ≠ 0 at hu_ne
      have hlam_pos : 0 < lam := hX.eigenvalues_pos i
      let w : Fin d → ℂ := Bir2 *ᵥ u
      have hBr2_w : Br2 *ᵥ w = u := by
        dsimp [w, Br2, Bir2]
        rw [mulVec_mulVec, self_mul_matPosRpow_neg hB (r / 2), one_mulVec]
      have hw_ne : w ≠ 0 := fun h0 => hu_ne (by rw [← hBr2_w, h0, mulVec_zero])
      -- Generalized eigenvalue identity: `A^r *ᵥ w = lam • (B^r *ᵥ w)`
      have hgen : matPosRpow A r *ᵥ w = (lam : ℂ) • (matPosRpow B r *ᵥ w) := by
        have h1 : Br2 *ᵥ (X *ᵥ u) = Br2 *ᵥ ((lam : ℂ) • u) := congrArg (Br2 *ᵥ ·) hXu
        have hL : Br2 *ᵥ (X *ᵥ u) = matPosRpow A r *ᵥ w := by
          dsimp [X, w]
          simp only [mulVec_mulVec, ← Matrix.mul_assoc]
          have h11 : Br2 * Bir2 = 1 := self_mul_matPosRpow_neg hB (r / 2)
          rw [h11, Matrix.one_mul]
        have hR : Br2 *ᵥ ((lam : ℂ) • u) = (lam : ℂ) • (matPosRpow B r *ᵥ w) := by
          rw [mulVec_smul, ← hBr2_w, mulVec_mulVec]
          congr 2
          dsimp [Br2]
          rw [matPosRpow_add_of_isPD hB (r / 2) (r / 2)]
          congr 1; ring
        rwa [hL, hR] at h1
      -- Multiply on the left by `B^{-p/2}` and use `r = p/2 + q/2`:
      have hr_split : r = p / 2 + q / 2 := by dsimp [r]; ring
      let z_vec : Fin d → ℂ := (matPosRpow B (-(p / 2)) * matPosRpow A (p / 2)) *ᵥ
        (matPosRpow A (q / 2) *ᵥ w)
      have hz_eq : z_vec = (lam : ℂ) • (matPosRpow B (q / 2) *ᵥ w) := by
        dsimp [z_vec]
        rw [mulVec_mulVec, Matrix.mul_assoc, matPosRpow_add_of_isPD hA (p / 2) (q / 2),
            ← hr_split, ← mulVec_mulVec, hgen, mulVec_smul, mulVec_mulVec]
        congr 1
        rw [hr_split, ← matPosRpow_add_of_isPD hB (p / 2) (q / 2), ← Matrix.mul_assoc,
            matPosRpow_neg_mul_self hB (p / 2), Matrix.one_mul]
      -- Compute Euclidean norm `Re (vecQuad 1 z_vec)` in both ways!
      have hnorm_rhs : (vecQuad 1 z_vec).re = lam ^ 2 * (vecQuad (matPosRpow B q) w).re := by
        rw [hz_eq]
        conv_lhs => unfold vecQuad
        rw [one_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hBq : star (matPosRpow B (q / 2) *ᵥ w) ⬝ᵥ (matPosRpow B (q / 2) *ᵥ w) =
            vecQuad (matPosRpow B q) w := by
          have hBq_fac : matPosRpow B q =
              (matPosRpow B (q / 2))ᴴ * 1 * (matPosRpow B (q / 2))ᴴᴴ := by
            rw [Matrix.mul_one, conjTranspose_conjTranspose,
                (isHermitian_matPosRpow B (q / 2)).eq, matPosRpow_add_of_isPD hB (q / 2) (q / 2)]
            congr 1; ring
          conv_rhs => rw [hBq_fac, vecQuad_conj, conjTranspose_conjTranspose]
          simp [vecQuad]
        rw [hBq, RCLike.star_def, Complex.conj_ofReal]
        have him0 : (vecQuad (matPosRpow B q) w).im = 0 :=
          vecQuad_im_zero_of_hermitian (isHermitian_matPosRpow B q) w
        have hmul_c : (lam : ℂ) * ((lam : ℂ) * vecQuad (matPosRpow B q) w) =
            ((lam ^ 2 : ℝ) : ℂ) * vecQuad (matPosRpow B q) w := by
          push_cast; ring
        rw [hmul_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him0]
        ring
      have hnorm_lhs : (vecQuad 1 z_vec).re ≤ (vecQuad (matPosRpow B q) w).re := by
        let u_q : Fin d → ℂ := matPosRpow A (q / 2) *ᵥ w
        have hz_quad : vecQuad 1 z_vec =
            vecQuad (matPosRpow A (p / 2) * matPosRpow B (-p) * matPosRpow A (p / 2)) u_q := by
          have hM_fac : matPosRpow A (p / 2) * matPosRpow B (-p) * matPosRpow A (p / 2) =
              (matPosRpow B (-(p / 2)) * matPosRpow A (p / 2))ᴴ * 1 *
                (matPosRpow B (-(p / 2)) * matPosRpow A (p / 2))ᴴᴴ := by
            rw [Matrix.mul_one, conjTranspose_conjTranspose, conjTranspose_mul,
                (isHermitian_matPosRpow A (p / 2)).eq,
                (isHermitian_matPosRpow B (-(p / 2))).eq]
            calc
              matPosRpow A (p / 2) * matPosRpow B (-p) * matPosRpow A (p / 2)
                  = matPosRpow A (p / 2) *
                      (matPosRpow B (-(p / 2)) * matPosRpow B (-(p / 2))) *
                      matPosRpow A (p / 2) := by
                    rw [matPosRpow_add_of_isPD hB (-(p / 2)) (-(p / 2))]
                    congr 2; congr 1; ring
              _ = (matPosRpow A (p / 2) * matPosRpow B (-(p / 2))) *
                    (matPosRpow B (-(p / 2)) * matPosRpow A (p / 2)) := by
                    simp only [Matrix.mul_assoc]
          conv_rhs => rw [hM_fac, vecQuad_conj, conjTranspose_conjTranspose]
        have hstep1 : (vecQuad 1 z_vec).re ≤ (vecQuad 1 u_q).re := by
          rw [hz_quad]
          have hle := hcontr_p.2 u_q
          rw [vecQuad_sub, Complex.sub_re] at hle
          linarith
        have huq_quad : vecQuad 1 u_q = vecQuad (matPosRpow A q) w := by
          have hAq_fac : matPosRpow A q =
              (matPosRpow A (q / 2))ᴴ * 1 * (matPosRpow A (q / 2))ᴴᴴ := by
            rw [Matrix.mul_one, conjTranspose_conjTranspose,
                (isHermitian_matPosRpow A (q / 2)).eq, matPosRpow_add_of_isPD hA (q / 2) (q / 2)]
            congr 1; ring
          conv_rhs => rw [hAq_fac, vecQuad_conj, conjTranspose_conjTranspose]
        have hstep2 : (vecQuad (matPosRpow A q) w).re ≤ (vecQuad (matPosRpow B q) w).re := by
          have hle := hq.2 w
          rw [vecQuad_sub, Complex.sub_re] at hle
          linarith
        rw [huq_quad] at hstep1
        exact le_trans hstep1 hstep2
      rw [hnorm_rhs] at hnorm_lhs
      have hBq_pos : 0 < (vecQuad (matPosRpow B q) w).re :=
        (isPD_matPosRpow hB q).2 w hw_ne
      have hlam_sq_le : lam ^ 2 ≤ 1 := by
        have hsub : 0 ≤ (1 - lam ^ 2) * (vecQuad (matPosRpow B q) w).re := by linarith
        have h1 : 0 ≤ 1 - lam ^ 2 := nonneg_of_mul_nonneg_left hsub hBq_pos
        linarith
      nlinarith
    have hdiff : (1 : Matrix (Fin d) (Fin d) ℂ) - X = matCFC hX.1 (fun x => 1 - x) := by
      conv_lhs =>
        rw [← matCFC_const_one hX.1]
        arg 2
        rw [← matCFC_id hX.1]
      rw [matCFC_sub]
    rw [LoewnerLE, hdiff]
    exact isPSD_matCFC hX.1 fun i => by linarith [heig_le1 i]
  -- Step 3: Conjugate `X ≼ₗ 1` by `B^{r/2}` to obtain `A^r ≼ₗ B^r`!
  have hconj_end := hX_le_1.conj Br2
  rw [hBr2_H.eq, Matrix.mul_one] at hconj_end
  have hBr : Br2 * Br2 = matPosRpow B r := by
    dsimp [Br2]; rw [matPosRpow_add_of_isPD hB (r / 2) (r / 2)]; congr 1; ring
  have hAr : Br2 * X * Br2 = matPosRpow A r := by
    dsimp [X]
    calc
      Br2 * (Bir2 * matPosRpow A r * Bir2) * Br2
          = (Br2 * Bir2) * matPosRpow A r * (Bir2 * Br2) := by simp only [Matrix.mul_assoc]
      _ = matPosRpow A r := by
          rw [self_mul_matPosRpow_neg hB (r / 2), matPosRpow_neg_mul_self hB (r / 2),
              Matrix.one_mul, Matrix.mul_one]
  rwa [hAr, hBr] at hconj_end

/-- Dyadic Loewner–Heinz monotonicity: for all `k : ℕ` and `m ≤ 2^k`,
    `0 ≺ A ≼ₗ B ⟹ A^{m / 2^k} ≼ₗ B^{m / 2^k}`. -/
lemma loewner_matPosRpow_dyadic {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) :
    ∀ (k : ℕ) {m : ℕ}, m ≤ 2 ^ k →
      matPosRpow A ((m : ℝ) / (2 : ℝ) ^ k) ≼ₗ matPosRpow B ((m : ℝ) / (2 : ℝ) ^ k)
  | 0, m, hm => by
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simp [matPosRpow_zero_of_isPD hA, matPosRpow_zero_of_isPD hB, LoewnerLE.refl]
    · simpa [matPosRpow_one_of_isPSD hA.isPSD, matPosRpow_one_of_isPSD hB.isPSD] using hAB
  | k + 1, m, hm => by
    by_cases h_even : Even m
    · rcases h_even with ⟨j, rfl⟩
      have hj : j ≤ 2 ^ k := by
        rw [pow_succ] at hm; omega
      have heq : (((j + j : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = (j : ℝ) / (2 : ℝ) ^ k := by
        push_cast; rw [pow_succ]; ring
      rw [heq]
      exact loewner_matPosRpow_dyadic hA hB hAB k hj
    · have h_odd : Odd m := Nat.not_even_iff_odd.mp h_even
      rcases h_odd with ⟨j, rfl⟩
      have hj1 : j + 1 ≤ 2 ^ k := by
        rw [pow_succ] at hm; omega
      have hj0 : j ≤ 2 ^ k := by omega
      have ih_j := loewner_matPosRpow_dyadic hA hB hAB k hj0
      have ih_j1 := loewner_matPosRpow_dyadic hA hB hAB k hj1
      have hmid := loewner_matPosRpow_midpoint hA hB ih_j ih_j1
      have heq : (((j : ℝ) / (2 : ℝ) ^ k + ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) / 2) =
          (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
        push_cast; rw [pow_succ]; ring
      rwa [heq] at hmid

lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun t : ℝ => ∑ i ∈ insert a s, f i t) =
        fun t : ℝ => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_sum_nat_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun k : ℕ => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun k : ℕ => ∑ i ∈ insert a s, f i k) =
        fun k : ℕ => f a k + ∑ i ∈ s, f i k := by
      ext k; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `t ↦ Re (vecQuad (matPosRpow A t) v)` for `IsPD A`. -/
lemma continuous_vecQuad_matPosRpow_pd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (v : Fin d → ℂ) :
    Continuous (fun t : ℝ => (vecQuad (matPosRpow A t) v).re) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  let w : Fin d → ℂ := Uᴴ *ᵥ v
  have hformula : (fun t : ℝ => (vecQuad (matPosRpow A t) v).re) =
      fun t : ℝ => ∑ i : Fin d, (hA.1.eigenvalues i) ^ t * Complex.normSq (w i) := by
    ext t
    rw [matPosRpow_eq_matCFC hA.1]
    unfold matCFC
    rw [vecQuad_conj]
    change (vecQuad (Matrix.diagonal _) w).re = _
    unfold vecQuad
    simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos := hA.eigenvalues_pos i
    simp only [hpos, ↓reduceIte]
    have h1 : (starRingEnd ℂ) (w i) * ((((hA.1.eigenvalues i) ^ t : ℝ) : ℂ) * w i) =
        (((hA.1.eigenvalues i) ^ t : ℝ) : ℂ) * (w i * (starRingEnd ℂ) (w i)) := by ring
    rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.ofReal_re]
  rw [hformula]
  refine continuous_sum_real Finset.univ _ fun i _ => ?_
  have hfun : (fun t : ℝ => (hA.1.eigenvalues i) ^ t) =
      fun t : ℝ => Real.exp (Real.log (hA.1.eigenvalues i) * t) := by
    ext t; exact Real.rpow_def_of_pos (hA.eigenvalues_pos i) t
  have hcont_pow : Continuous (fun t : ℝ => (hA.1.eigenvalues i) ^ t) := by
    rw [hfun]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact hcont_pow.mul continuous_const

/-- **Full Strictly Positive-Definite Loewner–Heinz Theorem**:
    For ALL `r ∈ [0, 1]`, `0 ≺ A ≼ₗ B ⟹ A^r ≼ₗ B^r`. -/
theorem loewner_matPosRpow_mono_pd {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    matPosRpow A r ≼ₗ matPosRpow B r := by
  refine ⟨(isHermitian_matPosRpow B r).sub (isHermitian_matPosRpow A r), fun v => ?_⟩
  let mseq : ℕ → ℕ := fun k => Nat.floor (r * (2 : ℝ) ^ k)
  let rseq : ℕ → ℝ := fun k => (mseq k : ℝ) / (2 : ℝ) ^ k
  have hm_le : ∀ k : ℕ, mseq k ≤ 2 ^ k := by
    intro k
    have h2k_pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hmul_le : r * (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      calc
        r * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hr1 h2k_pos
        _ = (2 : ℝ) ^ k := one_mul _
    exact Nat.floor_le_of_le hmul_le
  have hrseq_tendsto : Tendsto rseq atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose `k` with `(1/2)^k < ε`
    have h_half : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (Metric.tendsto_atTop.mp h_half ε hε) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hnn : 0 ≤ r * (2 : ℝ) ^ k := mul_nonneg hr0 (le_of_lt h2k_pos)
    have hfl_le : (mseq k : ℝ) ≤ r * (2 : ℝ) ^ k := Nat.floor_le hnn
    have hlt_fl : r * (2 : ℝ) ^ k < (mseq k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_ge : rseq k ≤ r := by
      dsimp [rseq]
      exact (div_le_iff₀ h2k_pos).mpr hfl_le
    have hr_lt : r - rseq k < (1 / 2 : ℝ) ^ k := by
      dsimp [rseq]
      have h1 : r - (mseq k : ℝ) / (2 : ℝ) ^ k =
          (r * (2 : ℝ) ^ k - (mseq k : ℝ)) / (2 : ℝ) ^ k := by
        field_simp [ne_of_gt h2k_pos]
      rw [h1, one_div, inv_pow]
      have h2 : (r * (2 : ℝ) ^ k - (mseq k : ℝ)) / (2 : ℝ) ^ k < 1 / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_right (by linarith) h2k_pos
      simpa [one_div] using h2
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    have hNk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hNk
    linarith
  let g : ℝ → ℝ := fun t => (vecQuad (matPosRpow B t - matPosRpow A t) v).re
  have hg_cont : Continuous g := by
    have hgeq : g = fun t => (vecQuad (matPosRpow B t) v).re - (vecQuad (matPosRpow A t) v).re := by
      ext t; dsimp [g]; rw [vecQuad_sub, Complex.sub_re]
    rw [hgeq]
    exact (continuous_vecQuad_matPosRpow_pd hB v).sub (continuous_vecQuad_matPosRpow_pd hA v)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g (rseq k) := fun k =>
    (loewner_matPosRpow_dyadic hA hB hAB k (hm_le k)).2 v
  exact ge_of_tendsto (hg_cont.continuousAt.tendsto.comp hrseq_tendsto)
    (Eventually.of_forall hg_nonneg)

/-- **Full Positive-Semidefinite Loewner–Heinz Theorem**:
    For ALL `r ∈ (0, 1]`, `0 ≼ₗ A ≼ₗ B ⟹ A^r ≼ₗ B^r`! -/
theorem loewner_matPosRpow_mono_psd {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hAB : A ≼ₗ B) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    matPosRpow A r ≼ₗ matPosRpow B r := by
  refine ⟨(isHermitian_matPosRpow B r).sub (isHermitian_matPosRpow A r), fun v => ?_⟩
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift_pd : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : IsPSD X) (k : ℕ),
      IsPD (X + (ε k : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    intro X hX k
    refine ⟨hX.1.add ((isPSD_one d).smul_real (le_of_lt (hε_pos k))).1, fun u hu => ?_⟩
    rw [vecQuad_add, Complex.add_re, vecQuad_smul_real]
    exact add_pos_of_nonneg_of_pos (hX.2 u) (mul_pos (hε_pos k) ((isPD_one d).2 u hu))
  have hshift_tendsto : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : IsPSD X),
      Tendsto (fun k : ℕ => (vecQuad (matPosRpow (X + (ε k : ℂ) • 1) r) v).re)
        atTop (𝓝 (vecQuad (matPosRpow X r) v).re) := by
    intro X hX
    let U : Matrix (Fin d) (Fin d) ℂ := hX.1.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := eigenvectorUnitary_mul_conj hX.1
    have hUhU : Uᴴ * U = 1 := conj_mul_eigenvectorUnitary hX.1
    let w : Fin d → ℂ := Uᴴ *ᵥ v
    have hX_lim : (vecQuad (matPosRpow X r) v).re =
        ∑ i : Fin d, (hX.1.eigenvalues i) ^ r * Complex.normSq (w i) := by
      rw [matPosRpow_eq_matCFC hX.1]
      unfold matCFC
      rw [vecQuad_conj]
      change (vecQuad (Matrix.diagonal _) w).re = _
      unfold vecQuad
      simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_val : (if 0 < hX.1.eigenvalues i then (hX.1.eigenvalues i) ^ r else 0) =
          (hX.1.eigenvalues i) ^ r := by
        by_cases hp : 0 < hX.1.eigenvalues i
        · simp [hp]
        · have hz : hX.1.eigenvalues i = 0 :=
            le_antisymm (not_lt.mp hp) (hX.eigenvalues_nonneg i)
          simp [hz, Real.zero_rpow (ne_of_gt hr0)]
      rw [hi_val]
      have h1 : (starRingEnd ℂ) (w i) * ((((hX.1.eigenvalues i) ^ r : ℝ) : ℂ) * w i) =
          (((hX.1.eigenvalues i) ^ r : ℝ) : ℂ) * (w i * (starRingEnd ℂ) (w i)) := by ring
      rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
    have hXk_eq : ∀ k : ℕ,
        (vecQuad (matPosRpow (X + (ε k : ℂ) • 1) r) v).re =
          ∑ i : Fin d, (hX.1.eigenvalues i + ε k) ^ r * Complex.normSq (w i) := by
      intro k
      have hXkH : (X + (ε k : ℂ) • 1).IsHermitian := (hshift_pd hX k).1
      have hdiag : X + (ε k : ℂ) • 1 =
          U * Matrix.diagonal (fun i => ((hX.1.eigenvalues i + ε k : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [← spectral_decomp hX.1]
        have h1U : (ε k : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
            U * Matrix.diagonal (fun _ : Fin d => (ε k : ℂ)) * Uᴴ := by
          have hd : Matrix.diagonal (fun _ : Fin d => (ε k : ℂ)) = (ε k : ℂ) • 1 := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        rw [h1U, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [diagonal_apply_ne _ hij]
      rw [matPosRpow_eq_of_unitary_diag hXkH U hUU hUhU _ hdiag r, vecQuad_conj]
      change (vecQuad (Matrix.diagonal _) w).re = _
      unfold vecQuad
      simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : 0 < hX.1.eigenvalues i + ε k :=
        add_pos_of_nonneg_of_pos (hX.eigenvalues_nonneg i) (hε_pos k)
      simp only [hpos, ↓reduceIte]
      have h1 : (starRingEnd ℂ) (w i) * ((((hX.1.eigenvalues i + ε k) ^ r : ℝ) : ℂ) * w i) =
          (((hX.1.eigenvalues i + ε k) ^ r : ℝ) : ℂ) * (w i * (starRingEnd ℂ) (w i)) := by ring
      rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
    simp_rw [hXk_eq, hX_lim]
    refine tendsto_sum_nat_real Finset.univ _ _ fun i _ => ?_
    have hadd_t : Tendsto (fun k : ℕ => hX.1.eigenvalues i + ε k) atTop (𝓝 (hX.1.eigenvalues i)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have hrpow_cont : ContinuousAt (fun x : ℝ => x ^ r) (hX.1.eigenvalues i) :=
      Real.continuousAt_rpow_const (hX.1.eigenvalues i) r (Or.inr (le_of_lt hr0))
    exact (hrpow_cont.tendsto.comp hadd_t).mul tendsto_const_nhds
  have hstep_k : ∀ k : ℕ,
      0 ≤ (vecQuad (matPosRpow (B + (ε k : ℂ) • 1) r) v).re -
            (vecQuad (matPosRpow (A + (ε k : ℂ) • 1) r) v).re := by
    intro k
    have hAB_k : A + (ε k : ℂ) • 1 ≼ₗ B + (ε k : ℂ) • 1 := by
      have hsub : (B + (ε k : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - (A + (ε k : ℂ) • 1) = B - A := by
        abel
      rw [LoewnerLE, hsub]
      exact hAB
    have hmono := loewner_matPosRpow_mono_pd (hshift_pd hA k) (hshift_pd hB k) hAB_k
      (le_of_lt hr0) hr1
    have hv := hmono.2 v
    rwa [vecQuad_sub, Complex.sub_re] at hv
  rw [vecQuad_sub, Complex.sub_re]
  exact ge_of_tendsto ((hshift_tendsto hB).sub (hshift_tendsto hA))
    (Eventually.of_forall hstep_k)

/-! ## 4. Trace Monotonicity & Hilbert–Schmidt Norm -/

/-- If `P ≽ 0` and `X ≼ₗ Y` (with `X, Y` Hermitian), then `Re Tr(P * X) ≤ Re Tr(P * Y)`. -/
lemma trace_mul_re_le_of_loewner {d : ℕ} {P X Y : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsPSD P) (hXY : X ≼ₗ Y) :
    (Matrix.trace (P * X)).re ≤ (Matrix.trace (P * Y)).re := by
  let S := matPosRpow P (1 / 2)
  have hSH : S.IsHermitian := isHermitian_matPosRpow P (1 / 2)
  have hS2 : S * S = P := matPosRpow_half_sq_of_isPSD hP
  have hdiff : Matrix.trace (P * Y) - Matrix.trace (P * X) =
      Matrix.trace (S * (Y - X) * Sᴴ) := by
    rw [← trace_sub, ← Matrix.mul_sub, ← hS2, hSH.eq]
    calc
      Matrix.trace ((S * S) * (Y - X))
          = Matrix.trace (S * (S * (Y - X))) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((S * (Y - X)) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * (Y - X) * S) := by simp [Matrix.mul_assoc]
  have hnonneg : 0 ≤ (Matrix.trace (S * (Y - X) * Sᴴ)).re :=
    (IsPSD.conj hXY S).trace_re_nonneg
  have hre := congrArg Complex.re hdiff
  rw [Complex.sub_re] at hre
  linarith

/-- Squared Hilbert–Schmidt norm `‖T‖_HS² = Re Tr(T * Tᴴ) = ∑ i, j, |T_{i,j}|²`. -/
def hsNormSq {r c : ℕ} (T : Matrix (Fin r) (Fin c) ℂ) : ℝ :=
  (Matrix.trace (T * Tᴴ)).re

/-- Hilbert–Schmidt norm `‖T‖_HS = √(Re Tr(T * Tᴴ))`. -/
def hsNorm {r c : ℕ} (T : Matrix (Fin r) (Fin c) ℂ) : ℝ :=
  Real.sqrt (hsNormSq T)

lemma hsNormSq_eq_sum_normSq {r c : ℕ} (T : Matrix (Fin r) (Fin c) ℂ) :
    hsNormSq T = ∑ i : Fin r, ∑ j : Fin c, Complex.normSq (T i j) := by
  simp only [hsNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma hsNormSq_nonneg {r c : ℕ} (T : Matrix (Fin r) (Fin c) ℂ) : 0 ≤ hsNormSq T :=
  (isPSD_mul_conjTranspose T).trace_re_nonneg

lemma hsNorm_nonneg {r c : ℕ} (T : Matrix (Fin r) (Fin c) ℂ) : 0 ≤ hsNorm T :=
  Real.sqrt_nonneg _

lemma hsNorm_sq {r c : ℕ} (T : Matrix (Fin r) (Fin c) ℂ) :
    (hsNorm T) ^ 2 = hsNormSq T :=
  Real.sq_sqrt (hsNormSq_nonneg T)

@[simp]
lemma hsNormSq_zero (r c : ℕ) : hsNormSq (0 : Matrix (Fin r) (Fin c) ℂ) = 0 := by
  simp [hsNormSq]

@[simp]
lemma hsNorm_zero (r c : ℕ) : hsNorm (0 : Matrix (Fin r) (Fin c) ℂ) = 0 := by
  simp [hsNorm]

lemma hsNormSq_mul_sqrt_eq_trace {r d : ℕ} (T : Matrix (Fin r) (Fin d) ℂ)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : IsPSD X) :
    hsNormSq (T * matPosRpow X (1 / 2)) = (Matrix.trace (T * X * Tᴴ)).re := by
  unfold hsNormSq
  rw [conjTranspose_mul, (isHermitian_matPosRpow X (1 / 2)).eq]
  have h1 : (T * matPosRpow X (1 / 2)) * (matPosRpow X (1 / 2) * Tᴴ) =
      T * (matPosRpow X (1 / 2) * matPosRpow X (1 / 2)) * Tᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, matPosRpow_half_sq_of_isPSD hX]

/-- Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product:
    `|Re Tr(A * Bᴴ)| ≤ hsNorm A * hsNorm B`. -/
lemma abs_trace_mul_conjTranspose_re_le {r c : ℕ}
    (A B : Matrix (Fin r) (Fin c) ℂ) :
    |(Matrix.trace (A * Bᴴ)).re| ≤ hsNorm A * hsNorm B := by
  by_cases hB0 : hsNormSq B = 0
  · have hBH : Bᴴ = 0 := eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one r) (by
      rw [Matrix.one_mul, conjTranspose_conjTranspose]; exact le_of_eq hB0)
    have hB : B = 0 := by simpa using congrArg Matrix.conjTranspose hBH
    subst hB
    simp [hsNorm]
  · have hB_pos : 0 < hsNormSq B := lt_of_le_of_ne (hsNormSq_nonneg B) (Ne.symm hB0)
    let t : ℝ := -((Matrix.trace (A * Bᴴ)).re / hsNormSq B)
    have hnonneg : 0 ≤ hsNormSq (A + (t : ℂ) • B) := hsNormSq_nonneg _
    have hBA : (Matrix.trace (B * Aᴴ)).re = (Matrix.trace (A * Bᴴ)).re := by
      have h : (A * Bᴴ)ᴴ = B * Aᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [← h]
      simp only [Matrix.trace, Matrix.diag, conjTranspose_apply, RCLike.star_def,
        Complex.re_sum, Complex.conj_re]
    have hexp : hsNormSq (A + (t : ℂ) • B) =
        hsNormSq A + 2 * t * (Matrix.trace (A * Bᴴ)).re + t ^ 2 * hsNormSq B := by
      unfold hsNormSq
      rw [conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← Complex.ofReal_mul,
          trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul]
      simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [hBA]
      ring
    rw [hexp] at hnonneg
    have hdisc : ((Matrix.trace (A * Bᴴ)).re) ^ 2 ≤ hsNormSq A * hsNormSq B := by
      have h1 : 0 ≤ hsNormSq A - ((Matrix.trace (A * Bᴴ)).re) ^ 2 / hsNormSq B := by
        have h2 : hsNormSq A + 2 * t * (Matrix.trace (A * Bᴴ)).re + t ^ 2 * hsNormSq B =
            hsNormSq A - ((Matrix.trace (A * Bᴴ)).re) ^ 2 / hsNormSq B := by
          dsimp [t]; field_simp [ne_of_gt hB_pos]; ring
        linarith
      have hdiv : ((Matrix.trace (A * Bᴴ)).re) ^ 2 / hsNormSq B ≤ hsNormSq A := by linarith
      exact (div_le_iff₀ hB_pos).mp hdiv
    have hsq := Real.sqrt_le_sqrt hdisc
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hsNormSq_nonneg A)] at hsq
    exact hsq

/-- Hilbert–Schmidt triangle inequality: `hsNorm (A + B) ≤ hsNorm A + hsNorm B`. -/
theorem hsNorm_add_le {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hsq : hsNormSq (A + B) ≤ (hsNorm A + hsNorm B) ^ 2 := by
    have hexp : hsNormSq (A + B) =
        hsNormSq A + 2 * (Matrix.trace (A * Bᴴ)).re + hsNormSq B := by
      unfold hsNormSq
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          trace_add, trace_add, trace_add]
      simp only [Complex.add_re]
      have hBA : (Matrix.trace (B * Aᴴ)).re = (Matrix.trace (A * Bᴴ)).re := by
        have h : (A * Bᴴ)ᴴ = B * Aᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        rw [← h]
        simp only [Matrix.trace, Matrix.diag, conjTranspose_apply, RCLike.star_def,
          Complex.re_sum, Complex.conj_re]
      rw [hBA]; ring
    have hcs : (Matrix.trace (A * Bᴴ)).re ≤ hsNorm A * hsNorm B :=
      le_trans (le_abs_self _) (abs_trace_mul_conjTranspose_re_le A B)
    rw [hexp]
    calc
      hsNormSq A + 2 * (Matrix.trace (A * Bᴴ)).re + hsNormSq B
          ≤ (hsNorm A) ^ 2 + 2 * (hsNorm A * hsNorm B) + (hsNorm B) ^ 2 := by
            rw [hsNorm_sq A, hsNorm_sq B]; linarith
      _ = (hsNorm A + hsNorm B) ^ 2 := by ring
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B))] at hrt

lemma hsNorm_neg {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ) :
    hsNorm (-A) = hsNorm A := by
  unfold hsNorm hsNormSq
  rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

lemma hsNorm_sub_le {r c : ℕ} (A B : Matrix (Fin r) (Fin c) ℂ) :
    hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [sub_eq_add_neg, ← hsNorm_neg B]
  exact hsNorm_add_le A (-B)

lemma hsNorm_sum_le {r c : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin r) (Fin c) ℂ) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (hsNorm_add_le _ _) (add_le_add_right ih _)

end CatalystCenterPetz
