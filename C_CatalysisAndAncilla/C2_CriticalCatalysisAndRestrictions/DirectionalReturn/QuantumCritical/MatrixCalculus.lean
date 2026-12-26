module

public import QuantumCritical.Basic

/-!
# Spectral Functional Calculus, Operator Geometric Mean, and Matrix Order Inequalities

This module develops the finite-dimensional Hermitian functional calculus and operator inequalities
shared across both pillars of `QuantumCritical`:
1. `matCFC`, `matPow`, `matLog` via `Matrix.IsHermitian.eigenvectorUnitary`, together with the
   basis-independent unitary diagonalization characterization `matCFC_eq_of_unitary_diag` and
   commutant preservation `matCFC_commute`;
2. Positive-definite operator geometric mean `geomMean A B hA hB t` (`A #_t B`) and the unique
   positive-definite Riccati operator `riccatiOp ρ₀ ρ₁ h₀ h₁` solving `M ρ₁ M = ρ₀`;
3. Tensor positivity (`isPD_matTensor`, `loewner_matTensor`, `loewner_matTensorPow`),
   operator inversion antitonicity (`loewner_inv_antitone`), square-root and dyadic-power
   operator monotonicity (`loewner_sqrt_mono`, `loewner_dyadic_pow_mono`),
   matrix Schatten–Hölder duality (`trace_mul_le_schatten`), and trace power monotonicity.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Basis-Independent Spectral Functional Calculus -/

lemma eigenvectorUnitary_mul_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2

lemma conjTranspose_mul_eigenvectorUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1

lemma spectral_decomp_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = A := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem.symm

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
  simp

lemma matCFC_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun x => x) = A :=
  spectral_decomp_eq hA

lemma matCFC_const_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun _ => 1) = 1 := by
  simp only [matCFC, Complex.ofReal_one, diagonal_one, Matrix.mul_one,
    eigenvectorUnitary_mul_conjTranspose]

lemma matCFC_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matCFC hA f * matCFC hA g = matCFC hA (fun x => f x * g x) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  calc matCFC hA f * matCFC hA g
      = U * (Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
          (Uᴴ * U) *
          Matrix.diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
        simp only [matCFC, U, Matrix.mul_assoc]
    _ = matCFC hA (fun x => f x * g x) := by
        rw [conjTranspose_mul_eigenvectorUnitary, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        simp only [matCFC, U, Complex.ofReal_mul]

lemma matCFC_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (matCFC hA f) = ∑ i : Fin d, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold matCFC
  rw [Matrix.trace_mul_cycle, conjTranspose_mul_eigenvectorUnitary, Matrix.one_mul,
    Matrix.trace_diagonal]

lemma matCFC_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (matCFC hA f).det = ∏ i : Fin d, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
  calc (U * D * Uᴴ).det
      = (U.det * D.det) * Uᴴ.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (Uᴴ.det * U.det) * D.det := by ring
    _ = (Uᴴ * U).det * D.det := by rw [← Matrix.det_mul]
    _ = ∏ i : Fin d, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
        rw [conjTranspose_mul_eigenvectorUnitary hA, Matrix.det_one, one_mul]
        exact Matrix.det_diagonal

lemma det_eq_prod_eigenvalues_complex {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    A.det = ∏ i : Fin d, ((hA.eigenvalues i : ℝ) : ℂ) := by
  conv_lhs => rw [← matCFC_id hA]
  exact matCFC_det hA (fun x => x)

lemma isPSD_diagonal_real {d : ℕ} {ev : Fin d → ℝ} (hev : ∀ i : Fin d, 0 ≤ ev i) :
    IsPSD (Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ))) := by
  refine ⟨?_, fun v => ?_⟩
  · simp only [IsHermitian, diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun i => by simp)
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

lemma isPSD_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 ≤ f (hA.eigenvalues i)) :
    IsPSD (matCFC hA f) :=
  (isPSD_diagonal_real hf).conj _

lemma isPD_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 < f (hA.eigenvalues i)) :
    IsPD (matCFC hA f) := by
  refine (isPD_diagonal_real hf).conj_of_ker_trivial _ fun v hv => ?_
  have h1 := congrArg ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ ·) hv
  simpa [mulVec_mulVec, eigenvectorUnitary_mul_conjTranspose hA] using h1

/-- Basis-independent characterization: ANY unitary diagonalization `A = V diag(ev) Vᴴ` computes `matCFC hA f`! -/
theorem matCFC_eq_of_unitary_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (V : Matrix (Fin d) (Fin d) ℂ)
    (hVV : V * Vᴴ = 1) (hVhV : Vᴴ * V = 1)
    (ev : Fin d → ℝ)
    (hdiag : A = V * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ)
    (f : ℝ → ℝ) :
    matCFC hA f = V * Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * Vᴴ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let W : Matrix (Fin d) (Fin d) ℂ := Vᴴ * U
  have hinter : Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
    have h1 : Vᴴ * A * U = Vᴴ * (V * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ) * U := by
      rw [← hdiag]
    have h2 : Vᴴ * A * U = Vᴴ * (U * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U := by
      rw [spectral_decomp_eq hA]
    have lhs : Vᴴ * (V * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ) * U =
        Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * W := by
      calc Vᴴ * (V * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ) * U
          = (Vᴴ * V) * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * (Vᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * W := by
            rw [hVhV, Matrix.one_mul]
    have rhs : Vᴴ * (U * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U =
        W * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
      calc Vᴴ * (U * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U
          = (Vᴴ * U) * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
            rw [conjTranspose_mul_eigenvectorUnitary hA, Matrix.mul_one]
    rw [← lhs, ← h1, h2, rhs]
  have hf_inter : Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hwij : W i j = 0
    · simp [hwij]
    · have hij := congrFun (congrFun hinter i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have heq_c : ((ev i : ℝ) : ℂ) = ((hA.eigenvalues j : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hwij
        rw [hij, mul_comm]
      have heq_r : ev i = hA.eigenvalues j := Complex.ofReal_injective heq_c
      rw [heq_r, mul_comm]
  calc matCFC hA f
      = (V * Vᴴ) * U * Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ)) * Uᴴ := by
        rw [hVV, Matrix.one_mul]; rfl
    _ = V * (W * Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ))) * Uᴴ := by
        simp only [W, Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * (Vᴴ * U)) * Uᴴ := by
        rw [← hf_inter]
    _ = V * Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * Vᴴ := by
        have h1 : V * (Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * (Vᴴ * U)) * Uᴴ =
            V * Matrix.diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * Vᴴ * (U * Uᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [h1, eigenvectorUnitary_mul_conjTranspose hA, Matrix.mul_one]

/-- Any matrix `B` that commutes with Hermitian `A` commutes with `matCFC hA f` for every `f : ℝ → ℝ`! -/
lemma matCFC_commute {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (B : Matrix (Fin d) (Fin d) ℂ) (hcomm : A * B = B * A) (f : ℝ → ℝ) :
    matCFC hA f * B = B * matCFC hA f := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let C : Matrix (Fin d) (Fin d) ℂ := Uᴴ * B * U
  have hD : Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * C =
      C * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
    have h1 : Uᴴ * (A * B) * U = Uᴴ * (B * A) * U := by rw [hcomm]
    conv_lhs at h1 => rw [← spectral_decomp_eq hA]
    conv_rhs at h1 => rw [← spectral_decomp_eq hA]
    have lhs : Uᴴ * (U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ * B) * U =
        Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * C := by
      calc Uᴴ * (U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ * B) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * B * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * C := by
            rw [conjTranspose_mul_eigenvectorUnitary hA, Matrix.one_mul]
    have rhs : Uᴴ * (B * (U * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ)) * U =
        C * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
      calc Uᴴ * (B * (U * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ)) * U
          = (Uᴴ * B * U) * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = C * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
            rw [conjTranspose_mul_eigenvectorUnitary hA, Matrix.mul_one]
    rwa [lhs, rhs] at h1
  have hfD : Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * C =
      C * Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hcij : C i j = 0
    · simp [hcij]
    · have hij := congrFun (congrFun hD i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have heq_c : ((hA.eigenvalues i : ℝ) : ℂ) = ((hA.eigenvalues j : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hcij
        rw [hij, mul_comm]
      rw [Complex.ofReal_injective heq_c, mul_comm]
  calc matCFC hA f * B
      = U * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ * B * (U * Uᴴ) := by
        rw [eigenvectorUnitary_mul_conjTranspose hA, Matrix.mul_one]; rfl
    _ = U * (Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * C) * Uᴴ := by
        simp only [C, Matrix.mul_assoc]
    _ = U * (C * Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ))) * Uᴴ := by
        rw [hfD]
    _ = (U * Uᴴ) * B * (U * Matrix.diagonal (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ)) * Uᴴ) := by
        simp only [C, Matrix.mul_assoc]
    _ = B * matCFC hA f := by
        rw [eigenvectorUnitary_mul_conjTranspose hA, Matrix.one_mul]; rfl

lemma isHermitian_transpose_iff {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρᵀ.IsHermitian ↔ ρ.IsHermitian := by
  constructor <;> intro h <;> ext i j
  · have hij := congrFun (congrFun h.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using hij
  · have hij := congrFun (congrFun h.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using hij

lemma matCFC_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (matCFC hA f)ᵀ = matCFC ((isHermitian_transpose_iff A).mpr hA) f := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℂ := Uᴴᵀ
  have hconj : Vᴴ = Uᵀ := by
    ext i j; simp [V, conjTranspose_apply, transpose_apply]
  have hVV : V * Vᴴ = 1 := by
    have h := congrArg Matrix.transpose (eigenvectorUnitary_mul_conjTranspose hA)
    simpa [V, hconj, U, transpose_mul, transpose_one] using h
  have hVhV : Vᴴ * V = 1 := by
    have h := congrArg Matrix.transpose (conjTranspose_mul_eigenvectorUnitary hA)
    simpa [V, hconj, U, transpose_mul, transpose_one] using h
  have hAT : Aᵀ = V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
    have h := congrArg Matrix.transpose (spectral_decomp_eq hA)
    simpa [V, hconj, U, transpose_mul, diagonal_transpose, Matrix.mul_assoc] using h.symm
  rw [matCFC_eq_of_unitary_diag ((isHermitian_transpose_iff A).mpr hA) V hVV hVhV hA.eigenvalues hAT f]
  unfold matCFC
  simp only [transpose_mul, diagonal_transpose, V, hconj, U, Matrix.mul_assoc]

/-! ## 2. Real Matrix Powers, Logarithms, Operator Geometric Mean, and Riccati Operator -/

/-- Matrix real power `A^p` via spectral functional calculus. -/
def matPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (p : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  matCFC hA (fun x => x ^ p)

/-- Matrix natural logarithm `log A` via spectral functional calculus. -/
def matLog {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  matCFC hA Real.log

lemma IsPD.eigenvalues_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (i : Fin d) : 0 < hA.1.eigenvalues i :=
  ((isPD_iff_posDef A).mp hA).eigenvalues_pos i

lemma IsPSD.eigenvalues_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (i : Fin d) : 0 ≤ hA.1.eigenvalues i :=
  ((isPSD_iff_posSemidef A).mp hA).eigenvalues_nonneg i

lemma isHermitian_matPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (p : ℝ) : (matPow hA p).IsHermitian :=
  isHermitian_matCFC hA _

lemma isHermitian_matLog {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (matLog hA).IsHermitian :=
  isHermitian_matCFC hA _

lemma isPD_matPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p : ℝ) : IsPD (matPow hA.1 p) :=
  isPD_matCFC hA.1 (fun i => Real.rpow_pos_of_pos (hA.eigenvalues_pos i) p)

lemma matPow_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matPow hA 0 = 1 := by
  simpa [matPow] using matCFC_const_one hA

lemma matPow_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matPow hA.1 1 = A := by
  unfold matPow
  have hcongr : matCFC hA.1 (fun x => x ^ (1 : ℝ)) = matCFC hA.1 (fun x => x) := by
    unfold matCFC
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hcongr, matCFC_id]

lemma matPow_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p q : ℝ) :
    matPow hA.1 p * matPow hA.1 q = matPow hA.1 (p + q) := by
  unfold matPow
  rw [matCFC_mul]
  unfold matCFC
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq]
    norm_cast
    exact (Real.rpow_add (hA.eigenvalues_pos i) p q).symm
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma matPow_neg_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p : ℝ) :
    matPow hA.1 (-p) * matPow hA.1 p = 1 := by
  rw [matPow_add hA (-p) p, neg_add_cancel, matPow_zero]

lemma self_mul_matPow_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p : ℝ) :
    matPow hA.1 p * matPow hA.1 (-p) = 1 := by
  rw [matPow_add hA p (-p), add_neg_cancel, matPow_zero]

lemma matPow_inv_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matPow hA.1 (-1) * A = 1 := by
  conv_rhs => rw [← matPow_neg_mul_self hA 1]
  rw [matPow_one hA]

lemma self_mul_matPow_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    A * matPow hA.1 (-1) = 1 := by
  conv_rhs => rw [← self_mul_matPow_neg hA 1]
  rw [matPow_one hA]

lemma matPow_half_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matPow hA.1 (1 / 2) * matPow hA.1 (1 / 2) = A := by
  rw [matPow_add hA (1 / 2) (1 / 2)]
  norm_num
  exact matPow_one hA

lemma matPow_nat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    ∀ m : ℕ, matPow hA.1 (m : ℝ) = A ^ m
  | 0 => by simp [matPow_zero]
  | m + 1 => by
    push_cast
    rw [ ← matPow_add hA (m : ℝ) 1, matPow_nat hA m, matPow_one hA, pow_succ]

lemma matPow_rpow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p q : ℝ) :
    matPow (isHermitian_matPow hA.1 p) q = matPow hA.1 (p * q) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  have hlhs : matPow (isHermitian_matPow hA.1 p) q =
      U * Matrix.diagonal (fun i => ((((hA.1.eigenvalues i) ^ p) ^ q : ℝ) : ℂ)) * Uᴴ :=
    matCFC_eq_of_unitary_diag (isHermitian_matPow hA.1 p) U
      (eigenvectorUnitary_mul_conjTranspose hA.1)
      (conjTranspose_mul_eigenvectorUnitary hA.1)
      (fun i => (hA.1.eigenvalues i) ^ p) rfl (fun x => x ^ q)
  rw [hlhs]
  unfold matPow matCFC
  congr 2
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  norm_cast
  exact (Real.rpow_mul (le_of_lt (hA.eigenvalues_pos i)) p q).symm

lemma trace_matLog_eq_log_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    (Matrix.trace (matLog hA.1)).re = Real.log (A.det.re) := by
  rw [matLog, matCFC_trace, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [← Real.log_prod (fun i _ => ne_of_gt (hA.eigenvalues_pos i))]
  congr 1
  rw [det_eq_prod_eigenvalues_complex hA.1]
  have hcast : (∏ i : Fin d, ((hA.1.eigenvalues i : ℝ) : ℂ)) =
      (((∏ i : Fin d, hA.1.eigenvalues i : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, (f i) ^ p) = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    exact (Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))).symm

lemma det_matPow_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) (p : ℝ) :
    ((matPow hA.1 p).det).re = (A.det.re) ^ p := by
  rw [matPow, matCFC_det, det_eq_prod_eigenvalues_complex hA.1]
  have h1 : (∏ i : Fin d, (((hA.1.eigenvalues i) ^ p : ℝ) : ℂ)) =
      (((∏ i : Fin d, (hA.1.eigenvalues i) ^ p : ℝ)) : ℂ) := by push_cast; rfl
  have h2 : (∏ i : Fin d, ((hA.1.eigenvalues i : ℝ) : ℂ)) =
      (((∏ i : Fin d, hA.1.eigenvalues i : ℝ)) : ℂ) := by push_cast; rfl
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  exact finset_prod_rpow_nonneg Finset.univ _ (fun i _ => le_of_lt (hA.eigenvalues_pos i)) p

/-- Invertible Hermitian matrix preserves `IsPD` under congruence `S * B * S`. -/
lemma isPD_conj_hermitian_inv {d : ℕ} {S S_inv B : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.IsHermitian) (hinv : S_inv * S = 1) (hB : IsPD B) :
    IsPD (S * B * S) := by
  have hrewrite : S * B * S = S * B * Sᴴ := by rw [hS.eq]
  rw [hrewrite]
  refine hB.conj_of_ker_trivial S fun v hv => ?_
  rw [hS.eq] at hv
  have h1 := congrArg (S_inv *ᵥ ·) hv
  simpa [mulVec_mulVec, hinv] using h1

/-- Weighted operator geometric mean `A #_t B = A^{1/2} (A^{-1/2} B A^{-1/2})^t A^{1/2}`
    for positive definite operators `A, B ≻ 0` and weight `t ∈ ℝ`. -/
def geomMean {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : IsPD A) (hB : IsPD B) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  matPow hA.1 (1 / 2) *
    matPow (isPD_conj_hermitian_inv (isHermitian_matPow hA.1 (-(1 / 2)))
      (self_mul_matPow_neg hA (1 / 2)) hB).1 t *
    matPow hA.1 (1 / 2)

lemma isPD_geomMean {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : IsPD A) (hB : IsPD B) (t : ℝ) :
    IsPD (geomMean A B hA hB t) := by
  unfold geomMean
  exact isPD_conj_hermitian_inv (isHermitian_matPow hA.1 (1 / 2))
    (matPow_neg_mul_self hA (1 / 2))
    (isPD_matPow (isPD_conj_hermitian_inv (isHermitian_matPow hA.1 (-(1 / 2)))
      (self_mul_matPow_neg hA (1 / 2)) hB) t)

lemma geomMean_zero {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : IsPD A) (hB : IsPD B) :
    geomMean A B hA hB 0 = A := by
  unfold geomMean
  rw [matPow_zero, Matrix.mul_one, matPow_half_sq hA]

lemma geomMean_one {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : IsPD A) (hB : IsPD B) :
    geomMean A B hA hB 1 = B := by
  unfold geomMean
  rw [matPow_one (isPD_conj_hermitian_inv (isHermitian_matPow hA.1 (-(1 / 2)))
      (self_mul_matPow_neg hA (1 / 2)) hB)]
  calc matPow hA.1 (1 / 2) * (matPow hA.1 (-(1 / 2)) * B * matPow hA.1 (-(1 / 2))) * matPow hA.1 (1 / 2)
      = (matPow hA.1 (1 / 2) * matPow hA.1 (-(1 / 2))) * B *
          (matPow hA.1 (-(1 / 2)) * matPow hA.1 (1 / 2)) := by
        simp only [Matrix.mul_assoc]
    _ = B := by
        rw [self_mul_matPow_neg hA (1 / 2), matPow_neg_mul_self hA (1 / 2),
          Matrix.one_mul, Matrix.mul_one]

/-- Positive-definite Pusz–Woronowicz / Riccati operator `M = ρ₁^{-1/2} (ρ₁^{1/2} ρ₀ ρ₁^{1/2})^{1/2} ρ₁^{-1/2}`
    solving `M ρ₁ M = ρ₀` for arbitrary faithful states `ρ₀, ρ₁ ≻ 0`. -/
def riccatiOp {d : ℕ} (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : IsPD ρ₀) (h₁ : IsPD ρ₁) : Matrix (Fin d) (Fin d) ℂ :=
  matPow h₁.1 (-(1 / 2)) *
    matPow (isPD_conj_hermitian_inv (isHermitian_matPow h₁.1 (1 / 2))
      (matPow_neg_mul_self h₁ (1 / 2)) h₀).1 (1 / 2) *
    matPow h₁.1 (-(1 / 2))

lemma isPD_riccatiOp {d : ℕ} (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : IsPD ρ₀) (h₁ : IsPD ρ₁) :
    IsPD (riccatiOp ρ₀ ρ₁ h₀ h₁) := by
  unfold riccatiOp
  exact isPD_conj_hermitian_inv (isHermitian_matPow h₁.1 (-(1 / 2)))
    (self_mul_matPow_neg h₁ (1 / 2))
    (isPD_matPow (isPD_conj_hermitian_inv (isHermitian_matPow h₁.1 (1 / 2))
      (matPow_neg_mul_self h₁ (1 / 2)) h₀) (1 / 2))

lemma riccatiOp_mul_eq {d : ℕ} (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : IsPD ρ₀) (h₁ : IsPD ρ₁) :
    riccatiOp ρ₀ ρ₁ h₀ h₁ * ρ₁ * riccatiOp ρ₀ ρ₁ h₀ h₁ = ρ₀ := by
  unfold riccatiOp
  let S := matPow h₁.1 (1 / 2)
  let Sinv := matPow h₁.1 (-(1 / 2))
  let hW : IsPD (S * ρ₀ * S) :=
    isPD_conj_hermitian_inv (isHermitian_matPow h₁.1 _) (matPow_neg_mul_self h₁ (1 / 2)) h₀
  let Wsqrt := matPow hW.1 (1 / 2)
  have hρ₁ : ρ₁ = S * S := (matPow_half_sq h₁).symm
  have hSinvS : Sinv * S = 1 := matPow_neg_mul_self h₁ (1 / 2)
  have hSSinv : S * Sinv = 1 := self_mul_matPow_neg h₁ (1 / 2)
  have hWsq : Wsqrt * Wsqrt = S * ρ₀ * S := matPow_half_sq hW
  calc (Sinv * Wsqrt * Sinv) * ρ₁ * (Sinv * Wsqrt * Sinv)
      = Sinv * Wsqrt * (Sinv * S) * (S * Sinv) * Wsqrt * Sinv := by
        rw [hρ₁]; simp only [Matrix.mul_assoc]
    _ = Sinv * (Wsqrt * Wsqrt) * Sinv := by
        rw [hSinvS, hSSinv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (Sinv * S) * ρ₀ * (S * Sinv) := by
        rw [hWsq]; simp only [Matrix.mul_assoc]
    _ = ρ₀ := by
        rw [hSinvS, hSSinv, Matrix.one_mul, Matrix.mul_one]

/-! ## 3. Tensor Positivity and Operator Order Monotonicity -/

lemma isPSD_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊗ₘ B) := by
  let S := matCFC hA.1 Real.sqrt
  have hSH : S.IsHermitian := isHermitian_matCFC hA.1 Real.sqrt
  have hS2 : S * S = A := by
    rw [matCFC_mul]
    have hcongr : matCFC hA.1 (fun x => Real.sqrt x * Real.sqrt x) = matCFC hA.1 (fun x => x) := by
      unfold matCFC
      congr 2
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      norm_cast
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    rw [hcongr, matCFC_id]
  have hfac : A ⊗ₘ B =
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) *
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ := by
    rw [matTensor_conjTranspose, hSH.eq, conjTranspose_one, matTensor_mul, matTensor_mul]
    simp [hS2]
  rw [hfac]
  exact (isPSD_one_matTensor hB).conj _

lemma isPD_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPD A) (hB : IsPD B) :
    IsPD (A ⊗ₘ B) := by
  let S := matPow hA.1 (1 / 2)
  let Sinv := matPow hA.1 (-(1 / 2))
  have hSH : (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)).IsHermitian :=
    isHermitian_matTensor (isHermitian_matPow hA.1 _) isHermitian_one
  have hinv : (Sinv ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * (S ⊗ₘ 1) = 1 := by
    rw [matTensor_mul, matPow_neg_mul_self hA (1 / 2), Matrix.mul_one, matTensor_one]
  have hfac : A ⊗ₘ B =
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) *
      (S ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
    rw [matTensor_mul, matTensor_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [show S * S = A from matPow_half_sq hA]
  rw [hfac]
  exact isPD_conj_hermitian_inv hSH hinv (isPD_one_matTensor hB)

lemma isPD_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    ∀ n : ℕ, IsPD (matTensorPow A n)
  | 0 => isPD_one 1
  | n + 1 => isPD_matTensor (isPD_matTensorPow hA n) hA

lemma isPSD_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    ∀ n : ℕ, IsPSD (matTensorPow A n)
  | 0 => isPSD_one 1
  | n + 1 => isPSD_matTensor (isPSD_matTensorPow hA n) hA

lemma loewner_matTensor {d₁ d₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ} {B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA₁ : IsPSD A₁) (hB₂ : IsPSD B₂) (hA : A₁ ≼ₗ A₂) (hB : B₁ ≼ₗ B₂) :
    A₁ ⊗ₘ B₁ ≼ₗ A₂ ⊗ₘ B₂ := by
  have hdecomp : A₂ ⊗ₘ B₂ - A₁ ⊗ₘ B₁ = (A₂ - A₁) ⊗ₘ B₂ + A₁ ⊗ₘ (B₂ - B₁) := by
    rw [matTensor_sub_left, matTensor_sub_right]
    abel
  rw [LoewnerLE, hdecomp]
  exact (isPSD_matTensor hA hB₂).add (isPSD_matTensor hA₁ hB)

lemma loewner_matTensorPow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hAB : A ≼ₗ B) :
    ∀ n : ℕ, matTensorPow A n ≼ₗ matTensorPow B n
  | 0 => LoewnerLE.refl 1
  | n + 1 => by
    have hB : IsPSD B := by
      have : B = (B - A) + A := by abel
      rw [this]; exact hAB.add hA
    exact loewner_matTensor (isPSD_matTensorPow hA n) hB (loewner_matTensorPow hA hAB n) hAB

/-- Operator inversion is antitone: `0 ≺ A ≼ₗ B ⟹ B⁻¹ ≼ₗ A⁻¹`. -/
theorem loewner_inv_antitone {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) :
    matPow hB.1 (-1) ≼ₗ matPow hA.1 (-1) := by
  let Ah := matPow hA.1 (1 / 2)
  let Aih := matPow hA.1 (-(1 / 2))
  have hAihH : Aih.IsHermitian := isHermitian_matPow hA.1 _
  have hAhH : Ah.IsHermitian := isHermitian_matPow hA.1 _
  let C := Aih * B * Aih
  have hC : IsPD C := isPD_conj_hermitian_inv hAihH (self_mul_matPow_neg hA (1 / 2)) hB
  have h1_le_C : (1 : Matrix (Fin d) (Fin d) ℂ) ≼ₗ C := by
    have hconj := hAB.conj Aih
    have hAA : Aih * A * Aihᴴ = 1 := by
      rw [hAihH.eq]
      calc Aih * A * Aih = Aih * (Ah * Ah) * Aih := by rw [matPow_half_sq hA]
        _ = (Aih * Ah) * (Ah * Aih) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [matPow_neg_mul_self hA (1 / 2), self_mul_matPow_neg hA (1 / 2), Matrix.mul_one]
    have hBB : Aih * B * Aihᴴ = C := by rw [hAihH.eq]
    rwa [hAA, hBB] at hconj
  -- Every eigenvalue of `C` is `≥ 1`, so every eigenvalue of `1 - C⁻¹` is `1 - λ⁻¹ ≥ 0`!
  have hCinv_le_1 : matPow hC.1 (-1) ≼ₗ 1 := by
    have heig_ge1 : ∀ i : Fin d, 1 ≤ hC.1.eigenvalues i := by
      intro i
      let v : Fin d → ℂ := fun k => (hC.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) k i
      have hv_norm : (vecQuad 1 v).re = 1 := by
        have hU := conjTranspose_mul_eigenvectorUnitary hC.1
        have hii := congrFun (congrFun hU i) i
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hii
        unfold vecQuad
        simp only [one_mulVec, dotProduct, Pi.star_apply, v]
        rw [hii, Complex.one_re]
      have hv_C : (vecQuad C v).re = hC.1.eigenvalues i := by
        let Uc : Matrix (Fin d) (Fin d) ℂ := hC.1.eigenvectorUnitary
        have hspec : Uc * Matrix.diagonal (fun j => ((hC.1.eigenvalues j : ℝ) : ℂ)) * Ucᴴ = C :=
          spectral_decomp_eq hC.1
        have hU : Ucᴴ * Uc = 1 := conjTranspose_mul_eigenvectorUnitary hC.1
        have hcol : v = Uc *ᵥ Pi.single i 1 := by
          ext k; simp [v, Uc, mulVec]
        have hCv : C *ᵥ v = ((hC.1.eigenvalues i : ℝ) : ℂ) • v := by
          calc C *ᵥ v
              = (Uc * Matrix.diagonal (fun j => ((hC.1.eigenvalues j : ℝ) : ℂ)) * Ucᴴ) *ᵥ
                  (Uc *ᵥ Pi.single i 1) := by
                rw [hcol]; exact congrFun (congrArg mulVec hspec.symm) _
            _ = Uc *ᵥ (Matrix.diagonal (fun j => ((hC.1.eigenvalues j : ℝ) : ℂ)) *ᵥ
                  ((Ucᴴ * Uc) *ᵥ Pi.single i 1)) := by
                simp only [mulVec_mulVec, Matrix.mul_assoc]
            _ = ((hC.1.eigenvalues i : ℝ) : ℂ) • v := by
                rw [hU, one_mulVec]
                have h2 : Matrix.diagonal (fun j => ((hC.1.eigenvalues j : ℝ) : ℂ)) *ᵥ Pi.single i 1 =
                    ((hC.1.eigenvalues i : ℝ) : ℂ) • Pi.single i 1 := by
                  ext j
                  by_cases hji : j = i
                  · subst hji; simp [mulVec_single]
                  · simp [mulVec_single, hji]
                rw [h2, mulVec_smul, ← hcol]
        unfold vecQuad
        rw [hCv, dotProduct_smul, smul_eq_mul]
        have h1 : star v ⬝ᵥ v = vecQuad 1 v := by simp [vecQuad]
        rw [h1]
        have h1im : (vecQuad 1 v).im = 0 := vecQuad_im_zero_of_hermitian isHermitian_one v
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hv_norm, h1im]
        ring
      have hsub := h1_le_C.2 v
      rw [vecQuad_sub, Complex.sub_re, hv_C, hv_norm] at hsub
      linarith
    have hdiff : (1 : Matrix (Fin d) (Fin d) ℂ) - matPow hC.1 (-1) =
        matCFC hC.1 (fun x => 1 - x ^ (-1 : ℝ)) := by
      rw [← matCFC_const_one hC.1]
      unfold matPow matCFC
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [LoewnerLE, hdiff]
    refine isPSD_matCFC hC.1 fun i => ?_
    have hge1 := heig_ge1 i
    have hpos : 0 < hC.1.eigenvalues i := by linarith
    rw [Real.rpow_neg_one]
    have hinv_le : (hC.1.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    linarith
  have hconj2 := hCinv_le_1.conj Aih
  have hBinv : Aih * matPow hC.1 (-1) * Aihᴴ = matPow hB.1 (-1) := by
    rw [hAihH.eq]
    -- Show `(Aih * C⁻¹ * Aih) * B = 1`, then right-multiply by `B⁻¹`!
    have hAihAh : Aih * Ah = 1 := matPow_neg_mul_self hA (1 / 2)
    have hAhAih : Ah * Aih = 1 := self_mul_matPow_neg hA (1 / 2)
    have hmulB : (Aih * matPow hC.1 (-1) * Aih) * B = 1 := by
      calc (Aih * matPow hC.1 (-1) * Aih) * B
          = (Aih * matPow hC.1 (-1) * Aih) * (Ah * C * Ah) := by
            have hBC : Ah * C * Ah = B := by
              calc Ah * (Aih * B * Aih) * Ah
                  = (Ah * Aih) * B * (Aih * Ah) := by simp only [Matrix.mul_assoc]
                _ = B := by rw [hAhAih, hAihAh, Matrix.one_mul, Matrix.mul_one]
            rw [hBC]
        _ = Aih * ((matPow hC.1 (-1) * ((Aih * Ah) * C)) * Ah) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hAihAh, Matrix.one_mul, matPow_inv_mul_self hC, Matrix.one_mul, hAihAh]
    calc Aih * matPow hC.1 (-1) * Aih
        = (Aih * matPow hC.1 (-1) * Aih) * (B * matPow hB.1 (-1)) := by
          rw [self_mul_matPow_inv hB, Matrix.mul_one]
      _ = ((Aih * matPow hC.1 (-1) * Aih) * B) * matPow hB.1 (-1) := by
          simp only [Matrix.mul_assoc]
      _ = matPow hB.1 (-1) := by rw [hmulB, Matrix.one_mul]
  have hAinv : Aih * 1 * Aihᴴ = matPow hA.1 (-1) := by
    rw [Matrix.mul_one, hAihH.eq]
    unfold Aih
    rw [matPow_add hA (-(1 / 2)) (-(1 / 2))]
    norm_num
  rwa [hBinv, hAinv] at hconj2

/-- Operator square root is monotone: `0 ≺ A ≼ₗ B ⟹ A^{1/2} ≼ₗ B^{1/2}` (5-line spectral proof!). -/
theorem loewner_sqrt_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) :
    matPow hA.1 (1 / 2) ≼ₗ matPow hB.1 (1 / 2) := by
  let Sa := matPow hA.1 (1 / 2)
  let Sb := matPow hB.1 (1 / 2)
  have hSa : IsPD Sa := isPD_matPow hA (1 / 2)
  have hSb : IsPD Sb := isPD_matPow hB (1 / 2)
  let D := Sb - Sa
  have hDH : D.IsHermitian := hSb.1.sub hSa.1
  -- Show every eigenvalue of Hermitian `D = Sb - Sa` is `≥ 0`!
  have hDeq : D = matCFC hDH (fun x => x) := (matCFC_id hDH).symm
  rw [LoewnerLE]
  change IsPSD D
  rw [hDeq]
  refine isPSD_matCFC hDH fun i => ?_
  let U : Matrix (Fin d) (Fin d) ℂ := hDH.eigenvectorUnitary
  let v : Fin d → ℂ := fun k => U k i
  have hv_ne : v ≠ 0 := by
    intro h0
    have hii := congrFun (congrFun (conjTranspose_mul_eigenvectorUnitary hDH) i) i
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hii
    have hzero : (∑ k : Fin d, star (U k i) * U k i) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : U k i = 0 := congrFun h0 k
      simp [hk]
    rw [hzero] at hii
    exact zero_ne_one hii
  have hDv : D *ᵥ v = ((hDH.eigenvalues i : ℝ) : ℂ) • v := by
    have hcol : v = U *ᵥ Pi.single i 1 := by ext k; simp [v, mulVec]
    have hspec : U * Matrix.diagonal (fun j => ((hDH.eigenvalues j : ℝ) : ℂ)) * Uᴴ = D :=
      spectral_decomp_eq hDH
    calc D *ᵥ v
        = (U * Matrix.diagonal (fun j => ((hDH.eigenvalues j : ℝ) : ℂ)) * Uᴴ) *ᵥ
            (U *ᵥ Pi.single i 1) := by
          rw [hcol]; exact congrFun (congrArg mulVec hspec.symm) _
      _ = U *ᵥ (Matrix.diagonal (fun j => ((hDH.eigenvalues j : ℝ) : ℂ)) *ᵥ
            ((Uᴴ * U) *ᵥ Pi.single i 1)) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = ((hDH.eigenvalues i : ℝ) : ℂ) • v := by
          rw [show Uᴴ * U = 1 from conjTranspose_mul_eigenvectorUnitary hDH, one_mulVec]
          have h2 : Matrix.diagonal (fun j => ((hDH.eigenvalues j : ℝ) : ℂ)) *ᵥ Pi.single i 1 =
              ((hDH.eigenvalues i : ℝ) : ℂ) • Pi.single i 1 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [mulVec_single]
            · simp [mulVec_single, hji]
          rw [h2, mulVec_smul, ← hcol]
  -- Algebraic identity: `B - A = Sb * D + D * Sa`!
  have hSyl : B - A = Sb * D + D * Sa := by
    have hA2 : Sa * Sa = A := matPow_half_sq hA
    have hB2 : Sb * Sb = B := matPow_half_sq hB
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, hA2, hB2]
    abel
  have hq : vecQuad (B - A) v =
      ((hDH.eigenvalues i : ℝ) : ℂ) * (vecQuad Sb v + vecQuad Sa v) := by
    rw [hSyl, vecQuad_add]
    have h1 : vecQuad (Sb * D) v = ((hDH.eigenvalues i : ℝ) : ℂ) * vecQuad Sb v := by
      unfold vecQuad
      rw [← mulVec_mulVec, hDv, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : vecQuad (D * Sa) v = ((hDH.eigenvalues i : ℝ) : ℂ) * vecQuad Sa v := by
      -- `star v ⬝ᵥ (D *ᵥ (Sa *ᵥ v)) = star (D *ᵥ v) ⬝ᵥ (Sa *ᵥ v)` since `D` is Hermitian!
      have hstarD : star v ᵥ* D = ((hDH.eigenvalues i : ℝ) : ℂ) • star v := by
        have h := congrArg star hDv
        ext j
        have hj := congrFun h j
        simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def,
          Complex.conj_ofReal] at hj ⊢
        rw [← hj]
        simp only [vecMul, mulVec, dotProduct, map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hjk := congrFun (congrFun hDH.eq k) j
        simp only [conjTranspose_apply, RCLike.star_def] at hjk
        simp only [Pi.star_apply, RCLike.star_def]
        rw [hjk, mul_comm]
      unfold vecQuad
      rw [← mulVec_mulVec, dotProduct_mulVec, hstarD, smul_dotProduct, smul_eq_mul]
    rw [h1, h2, mul_add]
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

/-- Iterated dyadic operator power monotonicity: `0 ≺ A ≼ₗ B ⟹ A^{(1/2)^k} ≼ₗ B^{(1/2)^k}` for all `k : ℕ`! -/
theorem loewner_dyadic_pow_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPD B) (hAB : A ≼ₗ B) :
    ∀ k : ℕ, matPow hA.1 ((1 / 2 : ℝ) ^ k) ≼ₗ matPow hB.1 ((1 / 2 : ℝ) ^ k)
  | 0 => by simpa [pow_zero, matPow_one hA, matPow_one hB] using hAB
  | k + 1 => by
    have ih := loewner_dyadic_pow_mono hA hB hAB k
    have hstep := loewner_sqrt_mono (isPD_matPow hA ((1 / 2 : ℝ) ^ k))
      (isPD_matPow hB ((1 / 2 : ℝ) ^ k)) ih
    change matPow (isHermitian_matPow hA.1 ((1 / 2 : ℝ) ^ k)) (1 / 2) ≼ₗ
      matPow (isHermitian_matPow hB.1 ((1 / 2 : ℝ) ^ k)) (1 / 2) at hstep
    rw [matPow_rpow hA, matPow_rpow hB, ← pow_succ] at hstep
    exact hstep

end QuantumCritical
