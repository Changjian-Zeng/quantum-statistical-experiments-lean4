module

public import ZeroInterDuality.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matrix Spectral Functional Calculus, Root Fidelity, and Schatten Norms (`SpectralCalculus.lean`)

This module develops the finite-dimensional operator calculus on `Matrix (Fin d) (Fin d) ℂ`
underlying joint-exponent fidelity, two-parameter spectral log-moments, and block-diagonal
quantum statistical experiments:
1. Hermitian inner products, Cauchy–Schwarz inequality, and rank-one outer products on `ℂ^d`;
2. List-product Lagrange-interpolation proof of unitary-diagonalization invariance for arbitrary
   functions of eigenvalues, yielding canonical definitions and Kronecker tensor multiplicativity
   of `matPosRpow`, `psdSqrt`, `supportProj`, `schattenNorm`, `opNorm`, and `rootFidelity`;
3. Exact rectangular contraction / Uhlmann variational characterization of `rootFidelity`,
   giving immediate proofs of Loewner monotonicity and the CPTP data processing inequality
   `rootFidelity P Q ≤ rootFidelity (Φ.apply P) (Φ.apply Q)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ZeroInterDuality

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Complex Inner Products, Cauchy–Schwarz, and Rank-One Operators -/

/-- Standard Hermitian inner product `⟨u, w⟩ = ∑ k, conj (u k) * w k` on `ℂ^d`. -/
def innerVec {d : ℕ} (u w : Fin d → ℂ) : ℂ :=
  star u ⬝ᵥ w

/-- Squared Euclidean norm `‖u‖₂² = ∑ k, |u k|²`. -/
def normSqVec {d : ℕ} (u : Fin d → ℂ) : ℝ :=
  ∑ k : Fin d, Complex.normSq (u k)

/-- Euclidean norm `‖u‖₂ = √(∑ k, |u k|²)`. -/
def normVec {d : ℕ} (u : Fin d → ℂ) : ℝ :=
  Real.sqrt (normSqVec u)

lemma vecQuad_one_eq_normSqVec {d : ℕ} (v : Fin d → ℂ) :
    (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) v).re = normSqVec v :=
  vecQuad_one_re v

lemma normSqVec_nonneg {d : ℕ} (u : Fin d → ℂ) : 0 ≤ normSqVec u :=
  Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (u k)

lemma normVec_nonneg {d : ℕ} (u : Fin d → ℂ) : 0 ≤ normVec u :=
  Real.sqrt_nonneg _

lemma normVec_sq {d : ℕ} (u : Fin d → ℂ) : (normVec u) ^ 2 = normSqVec u :=
  Real.sq_sqrt (normSqVec_nonneg u)

lemma conj_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj]

lemma self_mul_conj_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj]

lemma innerVec_self {d : ℕ} (u : Fin d → ℂ) :
    innerVec u u = (normSqVec u : ℂ) := by
  simp only [innerVec, normSqVec, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => conj_mul_self_eq_normSq (u k)

lemma innerVec_self_re {d : ℕ} (u : Fin d → ℂ) :
    (innerVec u u).re = normSqVec u := by
  rw [innerVec_self, Complex.ofReal_re]

lemma normSqVec_eq_zero_iff {d : ℕ} {u : Fin d → ℂ} :
    normSqVec u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext k
    have hk : Complex.normSq (u k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (u i))).mp h k
        (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk
  · rintro rfl
    simp [normSqVec]

lemma innerVec_conj_symm {d : ℕ} (u w : Fin d → ℂ) :
    star (innerVec u w) = innerVec w u := by
  simp only [innerVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma innerVec_add_left {d : ℕ} (u₁ u₂ w : Fin d → ℂ) :
    innerVec (u₁ + u₂) w = innerVec u₁ w + innerVec u₂ w := by
  simp [innerVec, add_dotProduct]

lemma innerVec_add_right {d : ℕ} (u w₁ w₂ : Fin d → ℂ) :
    innerVec u (w₁ + w₂) = innerVec u w₁ + innerVec u w₂ := by
  simp [innerVec, dotProduct_add]

lemma innerVec_smul_left {d : ℕ} (c : ℂ) (u w : Fin d → ℂ) :
    innerVec (c • u) w = star c * innerVec u w := by
  simp [innerVec, smul_dotProduct]

lemma innerVec_smul_right {d : ℕ} (c : ℂ) (u w : Fin d → ℂ) :
    innerVec u (c • w) = c * innerVec u w := by
  simp [innerVec, dotProduct_smul, smul_eq_mul]

lemma innerVec_mulVec {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℂ)
    (u : Fin d₂ → ℂ) (w : Fin d₁ → ℂ) :
    innerVec u (M *ᵥ w) = innerVec (Mᴴ *ᵥ u) w := by
  have hstar : star u ᵥ* M = star (Mᴴ *ᵥ u) := by
    ext j
    simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [innerVec, dotProduct_mulVec, hstar]

/-- Cauchy–Schwarz inequality on `ℂ^d`: `|⟨u, w⟩|² ≤ ‖u‖₂² · ‖w‖₂²`. -/
lemma normSq_innerVec_le {d : ℕ} (u w : Fin d → ℂ) :
    Complex.normSq (innerVec u w) ≤ normSqVec u * normSqVec w := by
  by_cases hw : normSqVec w = 0
  · have hw0 : w = 0 := normSqVec_eq_zero_iff.mp hw
    subst hw0
    simp [innerVec, normSqVec]
  · have hw_pos : 0 < normSqVec w := lt_of_le_of_ne (normSqVec_nonneg w) (Ne.symm hw)
    let z : ℂ := innerVec u w
    let Nw : ℝ := normSqVec w
    let c : ℂ := star z / (Nw : ℂ)
    have hnonneg : 0 ≤ (innerVec (u - c • w) (u - c • w)).re := by
      rw [innerVec_self_re]; exact normSqVec_nonneg _
    have h1 : innerVec (u - c • w) (u - c • w) =
        innerVec u u - c * z - star c * star z + (star c * c) * innerVec w w := by
      have hwu : innerVec w u = star z := (innerVec_conj_symm u w).symm
      have hnegL : ∀ x y : Fin d → ℂ, innerVec (-x) y = -innerVec x y := by
        intro x y; simpa using innerVec_smul_left (-1 : ℂ) x y
      have hnegR : ∀ x y : Fin d → ℂ, innerVec x (-y) = -innerVec x y := by
        intro x y; simpa using innerVec_smul_right (-1 : ℂ) x y
      simp only [sub_eq_add_neg, innerVec_add_left, innerVec_add_right,
        hnegL, hnegR, innerVec_smul_left, innerVec_smul_right, hwu, z]
      ring
    have hsc : star c = z / (Nw : ℂ) := by
      change star (star z / (Nw : ℂ)) = z / (Nw : ℂ)
      rw [star_div₀, star_star]
      congr 1
      rw [RCLike.star_def, Complex.conj_ofReal]
    have hwnz : (Nw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hns : star z * z = (Complex.normSq z : ℂ) := conj_mul_self_eq_normSq z
    have hns2 : z * star z = (Complex.normSq z : ℂ) := self_mul_conj_eq_normSq z
    have hcalc : innerVec (u - c • w) (u - c • w) =
        ((normSqVec u - Complex.normSq z / Nw : ℝ) : ℂ) := by
      rw [h1, innerVec_self, innerVec_self, hsc]
      change (normSqVec u : ℂ) - (star z / (Nw : ℂ)) * z - (z / (Nw : ℂ)) * star z +
          ((z / (Nw : ℂ)) * (star z / (Nw : ℂ))) * (Nw : ℂ) =
        ((normSqVec u - Complex.normSq z / Nw : ℝ) : ℂ)
      have halg : (normSqVec u : ℂ) - (star z / (Nw : ℂ)) * z - (z / (Nw : ℂ)) * star z +
          ((z / (Nw : ℂ)) * (star z / (Nw : ℂ))) * (Nw : ℂ) =
          (normSqVec u : ℂ) - (star z * z) / (Nw : ℂ) - (z * star z) / (Nw : ℂ) +
            (z * star z) / (Nw : ℂ) := by
        field_simp [hwnz]
      rw [halg, hns, hns2]
      push_cast
      ring
    rw [hcalc, Complex.ofReal_re] at hnonneg
    have hdiv : Complex.normSq z / Nw ≤ normSqVec u := by linarith
    exact (div_le_iff₀ hw_pos).mp hdiv

lemma norm_innerVec_le {d : ℕ} (u w : Fin d → ℂ) :
    ‖innerVec u w‖ ≤ normVec u * normVec w := by
  have h := normSq_innerVec_le u w
  rw [← Complex.sq_norm] at h
  have hsq := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (normSqVec_nonneg u)] at hsq
  exact hsq

/-- Rank-one outer product `|u⟩⟨w|` on `ℂ^d × ℂ^m`. -/
def outerMat {d m : ℕ} (u : Fin d → ℂ) (w : Fin m → ℂ) : Matrix (Fin d) (Fin m) ℂ :=
  Matrix.of fun i j => u i * star (w j)

/-- Rank-one Hermitian operator `|v⟩⟨v|` on `ℂ^d`. -/
def rankOneProj {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  outerMat v v

lemma outerMat_conjTranspose {d m : ℕ} (u : Fin d → ℂ) (w : Fin m → ℂ) :
    (outerMat u w)ᴴ = outerMat w u := by
  ext i j
  simp [outerMat, conjTranspose_apply, mul_comm]

lemma outerMat_mulVec {d m : ℕ} (u : Fin d → ℂ) (w : Fin m → ℂ) (x : Fin m → ℂ) :
    outerMat u w *ᵥ x = (innerVec w x) • u := by
  ext i
  simp only [outerMat, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    innerVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma outerMat_mul_outerMat {d m k : ℕ}
    (u : Fin d → ℂ) (w₁ w₂ : Fin m → ℂ) (z : Fin k → ℂ) :
    outerMat u w₁ * outerMat w₂ z = (innerVec w₁ w₂) • outerMat u z := by
  ext i j
  simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    innerVec, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma vecQuad_rankOneProj {d : ℕ} (v x : Fin d → ℂ) :
    vecQuad (rankOneProj v) x = (Complex.normSq (innerVec v x) : ℂ) := by
  unfold vecQuad rankOneProj
  rw [outerMat_mulVec]
  change innerVec x ((innerVec v x) • v) = _
  rw [innerVec_smul_right, ← innerVec_conj_symm v x, self_mul_conj_eq_normSq]

lemma isPSD_rankOneProj {d : ℕ} (v : Fin d → ℂ) : IsPSD (rankOneProj v) := by
  refine ⟨?_, fun x => ?_⟩
  · simp [IsHermitian, rankOneProj, outerMat_conjTranspose]
  · rw [vecQuad_rankOneProj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

lemma trace_outerMat {d : ℕ} (u w : Fin d → ℂ) :
    Matrix.trace (outerMat u w) = innerVec w u := by
  simp only [Matrix.trace, Matrix.diag, outerMat, Matrix.of_apply, innerVec, dotProduct,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma trace_rankOneProj {d : ℕ} (v : Fin d → ℂ) :
    Matrix.trace (rankOneProj v) = (normSqVec v : ℂ) := by
  rw [rankOneProj, trace_outerMat, innerVec_self]

/-! ## 2. Lagrange Interpolation Unitary-Diagonalization Invariance -/

lemma unitary_mul_conjTranspose {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp U.2

lemma unitary_conjTranspose_mul {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp U.2

lemma isHermitian_spectral_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma conj_unitary_diag_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (d₁ d₂ : Fin d → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
        = U * Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂ * Uᴴ := by
            simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
            rw [diagonal_mul_diagonal]

lemma conj_unitary_diag_sub {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (d₁ d₂ : Fin d → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) - (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i - d₂ i) * Uᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

lemma conj_unitary_diag_smul {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (d₁ : Fin d → ℂ) :
    c • (U * Matrix.diagonal d₁ * Uᴴ) =
      U * Matrix.diagonal (fun i => c * d₁ i) * Uᴴ := by
  have h1 : c • (U * Matrix.diagonal d₁ * Uᴴ) = (U * (c • Matrix.diagonal d₁)) * Uᴴ := by
    rw [← smul_mul_assoc, mul_smul_comm]
  rw [h1]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

lemma IsPSD.eigenvalues_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A)
    (i : Fin d) : 0 ≤ hA.1.eigenvalues i := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.1.eigenvectorUnitary
  let v : Fin d → ℂ := U *ᵥ Pi.single i 1
  have hv := hA.2 v
  have hspec := isHermitian_spectral_eq hA.1
  have hq : vecQuad A v = (hA.1.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    rw [vecQuad_conj]
    have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
      dsimp [v]
      rw [mulVec_mulVec, hUU, one_mulVec]
    rw [hUv, vecQuad_stdBasis, diagonal_apply_eq]
  rw [hq, Complex.ofReal_re] at hv
  exact hv

/-- List-based Lagrange matrix product factor over a list of nodes `L : List ℝ`. -/
def lagrangeListMat {d : ℕ} (L : List ℝ) (a : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (L.map fun b => (((a - b : ℝ)⁻¹ : ℂ) • (X - (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))).prod

/-- Scalar evaluation of the same list-based Lagrange product factor. -/
def lagrangeListReal (L : List ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  (L.map fun b => ((a - b)⁻¹ * (x - b))).prod

lemma lagrangeListReal_self (L : List ℝ) (a : ℝ) (ha : a ∉ L) :
    lagrangeListReal L a a = 1 := by
  induction L with
  | nil => simp [lagrangeListReal]
  | cons b tl ih =>
    have hab : a ≠ b := fun h => ha (by simp [h])
    have hatl : a ∉ tl := fun h => ha (List.mem_cons_of_mem b h)
    simp only [lagrangeListReal, List.map_cons, List.prod_cons]
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab)]
    simpa [lagrangeListReal] using ih hatl

lemma lagrangeListReal_eq_zero (L : List ℝ) (a x : ℝ) (hx : x ∈ L) :
    lagrangeListReal L a x = 0 := by
  induction L with
  | nil => cases hx
  | cons b tl ih =>
    simp only [lagrangeListReal, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hxtl
    · simp
    · have h0 : lagrangeListReal tl a x = 0 := ih hxtl
      unfold lagrangeListReal at h0
      rw [h0, mul_zero]

lemma unitary_diag_lagrangeListMat {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1) (μ : Fin d → ℝ) (L : List ℝ) (a : ℝ) :
    lagrangeListMat L a (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (lagrangeListReal L a (μ i) : ℂ)) * Uᴴ := by
  induction L with
  | nil =>
    simp only [lagrangeListMat, lagrangeListReal, List.map_nil, List.prod_nil, Complex.ofReal_one]
    rw [diagonal_one, Matrix.mul_one, hUU]
  | cons b tl ih =>
    have hL : lagrangeListMat (b :: tl) a (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) =
        (((a - b : ℝ)⁻¹ : ℂ) •
          (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ - (b : ℂ) • 1)) *
        lagrangeListMat tl a (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) := rfl
    rw [hL, ih]
    have hid : (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ : Fin d => (b : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) =
          U * Matrix.diagonal (fun _ : Fin d => (1 : ℂ)) * Uᴴ := by
        rw [diagonal_one, Matrix.mul_one, hUU]
      conv_lhs => rw [h1]
      rw [conj_unitary_diag_smul]
      simp
    rw [hid, conj_unitary_diag_sub, conj_unitary_diag_smul, conj_unitary_diag_mul hU]
    have hfg : (fun i => (((a - b : ℝ)⁻¹ : ℂ) * ((μ i : ℂ) - (b : ℂ))) *
        (lagrangeListReal tl a (μ i) : ℂ)) =
        (fun i => (lagrangeListReal (b :: tl) a (μ i) : ℂ)) := by
      ext i
      have hr : lagrangeListReal (b :: tl) a (μ i) =
          ((a - b)⁻¹ * (μ i - b)) * lagrangeListReal tl a (μ i) := rfl
      rw [hr]
      push_cast
      rfl
    rw [hfg]

/-- Master unitary-diagonalization invariance theorem: if `A = U₁ diag(μ₁) U₁ᴴ = U₂ diag(μ₂) U₂ᴴ`
    for two unitary matrices `U₁, U₂`, then for EVERY function `f : ℝ → ℝ`,
    `U₁ diag(f ∘ μ₁) U₁ᴴ = U₂ diag(f ∘ μ₂) U₂ᴴ` and `∑ i, f(μ₁ i) = ∑ i, f(μ₂ i)`. -/
theorem unitary_diag_fun_eq {d : ℕ}
    {U₁ U₂ : Matrix (Fin d) (Fin d) ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hUU₁ : U₁ * U₁ᴴ = 1)
    (hU₂ : U₂ᴴ * U₂ = 1) (hUU₂ : U₂ * U₂ᴴ = 1)
    (μ₁ μ₂ : Fin d → ℝ)
    (heq : U₁ * Matrix.diagonal (fun i => (μ₁ i : ℂ)) * U₁ᴴ =
           U₂ * Matrix.diagonal (fun i => (μ₂ i : ℂ)) * U₂ᴴ)
    (f : ℝ → ℝ) :
    U₁ * Matrix.diagonal (fun i => (f (μ₁ i) : ℂ)) * U₁ᴴ =
      U₂ * Matrix.diagonal (fun i => (f (μ₂ i) : ℂ)) * U₂ᴴ ∧
    (∑ i : Fin d, f (μ₁ i)) = (∑ i : Fin d, f (μ₂ i)) := by
  classical
  let S : Finset ℝ := Finset.univ.image μ₁ ∪ Finset.univ.image μ₂
  let nodeList : ℝ → List ℝ := fun a => (S.erase a).toList
  let P : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
    fun X => ∑ a ∈ S, ((f a : ℂ) • lagrangeListMat (nodeList a) a X)
  have heval : ∀ (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
      (μ : Fin d → ℝ) (hμ : ∀ i : Fin d, μ i ∈ S),
      P (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Uᴴ := by
    intro U hU hUU μ hμ
    have hpull : P (U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) =
        U * (∑ a ∈ S, Matrix.diagonal
          (fun i => ((f a * lagrangeListReal (nodeList a) a (μ i) : ℝ) : ℂ))) * Uᴴ := by
      dsimp only [P]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [unitary_diag_lagrangeListMat hU hUU μ (nodeList a) a, conj_unitary_diag_smul]
      have hfg : (fun i => (f a : ℂ) * (lagrangeListReal (nodeList a) a (μ i) : ℂ)) =
          (fun i => ((f a * lagrangeListReal (nodeList a) a (μ i) : ℝ) : ℂ)) := by
        ext i; push_cast; rfl
      rw [hfg]
    rw [hpull]
    congr 2
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_eq_single (μ i)]
      · have hnot : μ i ∉ nodeList (μ i) := by
          dsimp [nodeList]; rw [Finset.mem_toList]; exact Finset.notMem_erase _ _
        rw [lagrangeListReal_self _ _ hnot, mul_one]
      · intro a _ hne
        have hmem : μ i ∈ nodeList a := by
          dsimp [nodeList]; rw [Finset.mem_toList]
          exact Finset.mem_erase.mpr ⟨hne.symm, hμ i⟩
        rw [lagrangeListReal_eq_zero _ _ _ hmem, mul_zero]
      · intro hnot
        exact False.elim (hnot (hμ i))
    · simp [diagonal_apply_ne _ hij]
  have hS₁ : ∀ i : Fin d, μ₁ i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem μ₁ (Finset.mem_univ i))
  have hS₂ : ∀ i : Fin d, μ₂ i ∈ S := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem μ₂ (Finset.mem_univ i))
  have hmat : U₁ * Matrix.diagonal (fun i => (f (μ₁ i) : ℂ)) * U₁ᴴ =
      U₂ * Matrix.diagonal (fun i => (f (μ₂ i) : ℂ)) * U₂ᴴ := by
    rw [← heval U₁ hU₁ hUU₁ μ₁ hS₁, ← heval U₂ hU₂ hUU₂ μ₂ hS₂, heq]
  refine ⟨hmat, ?_⟩
  have htr := congrArg (fun M => (Matrix.trace M).re) hmat
  have htrU : ∀ (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (μ : Fin d → ℝ),
      (Matrix.trace (U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Uᴴ)).re =
        ∑ i : Fin d, f (μ i) := by
    intro U hU μ
    rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag]
  rw [htrU U₁ hU₁ μ₁, htrU U₂ hU₂ μ₂] at htr
  exact htr

lemma unitary_diag_range_eq {d : ℕ}
    {U₁ U₂ : Matrix (Fin d) (Fin d) ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hUU₁ : U₁ * U₁ᴴ = 1)
    (hU₂ : U₂ᴴ * U₂ = 1) (hUU₂ : U₂ * U₂ᴴ = 1)
    (μ₁ μ₂ : Fin d → ℝ)
    (heq : U₁ * Matrix.diagonal (fun i => (μ₁ i : ℂ)) * U₁ᴴ =
           U₂ * Matrix.diagonal (fun i => (μ₂ i : ℂ)) * U₂ᴴ)
    (i : Fin d) :
    ∃ j : Fin d, μ₂ j = μ₁ i := by
  classical
  let f : ℝ → ℝ := fun t => if t = μ₁ i then 1 else 0
  have hsum := (unitary_diag_fun_eq hU₁ hUU₁ hU₂ hUU₂ μ₁ μ₂ heq f).2
  have hpos₁ : 0 < ∑ k : Fin d, f (μ₁ k) := by
    refine Finset.sum_pos' (fun k _ => by dsimp [f]; split_ifs <;> norm_num)
      ⟨i, Finset.mem_univ i, by simp [f]⟩
  rw [hsum] at hpos₁
  by_contra hno
  have hno' : ∀ k : Fin d, μ₂ k ≠ μ₁ i := fun k hk => hno ⟨k, hk⟩
  have hz : (∑ k : Fin d, f (μ₂ k)) = 0 :=
    Finset.sum_eq_zero fun k _ => by dsimp [f]; simp [hno' k]
  linarith

/-! ## 3. Matrix Powers `matPosRpow`, Square Roots, Support Projections, and Schatten Norms -/

/-- Real power `A^s` of a Hermitian matrix (truncated to positive eigenvalues, with `0`-th power
    equal to the orthogonal support projection `Π_A`). -/
def matPosRpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  open Classical in
  if hA : A.IsHermitian then
    let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
    U * Matrix.diagonal (fun i =>
      ((if 0 < hA.eigenvalues i then (hA.eigenvalues i) ^ s else 0 : ℝ) : ℂ)) * Uᴴ
  else 0

/-- Orthogonal support projection `Π_A = A^0` onto `range(A)` for a Hermitian matrix `A`. -/
def supportProj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matPosRpow A 0

/-- Positive semidefinite square root `√A = A^{1/2}` of a PSD matrix `A`. -/
def psdSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matPosRpow A (1 / 2 : ℝ)

/-- Pseudo-inverse square root `A^{+/2} = A^{-1/2}` on the positive support of `A`. -/
def psdPinverseSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matPosRpow A (- (1 / 2 : ℝ))

lemma matPosRpow_eq_of_unitary_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1) (μ : Fin d → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) (s : ℝ) :
    matPosRpow A s = U * Matrix.diagonal (fun i =>
      ((if 0 < μ i then (μ i) ^ s else 0 : ℝ) : ℂ)) * Uᴴ := by
  classical
  simp only [matPosRpow, hA, ↓reduceDIte]
  exact (unitary_diag_fun_eq
    (unitary_conjTranspose_mul hA.eigenvectorUnitary)
    (unitary_mul_conjTranspose hA.eigenvectorUnitary)
    hU hUU hA.eigenvalues μ
    ((isHermitian_spectral_eq hA).symm.trans hdiag)
    (fun t => if 0 < t then t ^ s else 0)).1

lemma isPSD_diagonal_of_nonneg {d : ℕ} (dvec : Fin d → ℝ) (hd : ∀ i, 0 ≤ dvec i) :
    IsPSD (Matrix.diagonal (fun i => (dvec i : ℂ))) := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  · simp only [vecQuad, mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [diagonal_apply_eq]
      have hc : star (v i) * ((dvec i : ℂ) * v i) = ((dvec i * Complex.normSq (v i) : ℝ) : ℂ) := by
        have h1 : star (v i) * ((dvec i : ℂ) * v i) = (dvec i : ℂ) * (v i * star (v i)) := by ring
        rw [h1, self_mul_conj_eq_normSq, Complex.ofReal_mul]
      rw [hc, Complex.ofReal_re]
      exact mul_nonneg (hd i) (Complex.normSq_nonneg _)
    · intro j _ hji; rw [diagonal_apply_ne _ (Ne.symm hji)]; simp
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

lemma isPSD_matPosRpow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (s : ℝ) :
    IsPSD (matPosRpow A s) := by
  classical
  simp only [matPosRpow, hA, ↓reduceDIte]
  refine (isPSD_diagonal_of_nonneg _ fun i => ?_).conj _
  split_ifs with hi
  · exact Real.rpow_nonneg (le_of_lt hi) s
  · exact le_refl 0

lemma matPosRpow_mul_matPosRpow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (s₁ s₂ : ℝ) :
    matPosRpow A s₁ * matPosRpow A s₂ = matPosRpow A (s₁ + s₂) := by
  classical
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let ev : Fin d → ℝ := hA.eigenvalues
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hA.eigenvectorUnitary
  have hspec := isHermitian_spectral_eq hA
  rw [matPosRpow_eq_of_unitary_diag hA hU hUU ev hspec s₁,
      matPosRpow_eq_of_unitary_diag hA hU hUU ev hspec s₂,
      matPosRpow_eq_of_unitary_diag hA hU hUU ev hspec (s₁ + s₂),
      conj_unitary_diag_mul hU]
  have hfg : (fun i => ((if 0 < ev i then (ev i) ^ s₁ else 0 : ℝ) : ℂ) *
      ((if 0 < ev i then (ev i) ^ s₂ else 0 : ℝ) : ℂ)) =
      (fun i => ((if 0 < ev i then (ev i) ^ (s₁ + s₂) else 0 : ℝ) : ℂ)) := by
    ext i
    by_cases hpos : 0 < ev i
    · simp only [hpos, ↓reduceIte, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
    · simp [hpos]
  rw [hfg]

lemma matPosRpow_one_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    matPosRpow A 1 = A := by
  let hAH := hA.1
  let U : Matrix (Fin d) (Fin d) ℂ := hAH.eigenvectorUnitary
  let ev : Fin d → ℝ := hAH.eigenvalues
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hAH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hAH.eigenvectorUnitary
  have hspec := isHermitian_spectral_eq hAH
  rw [matPosRpow_eq_of_unitary_diag hAH hU hUU ev hspec 1]
  conv_rhs => rw [hspec]
  have hfg : (fun i => ((if 0 < ev i then (ev i) ^ (1 : ℝ) else 0 : ℝ) : ℂ)) =
      (fun i => (hAH.eigenvalues i : ℂ)) := by
    ext i
    have hnn : 0 ≤ ev i := hA.eigenvalues_nonneg i
    by_cases hpos : 0 < ev i
    · simp [hpos, ev]
    · have hz : ev i = 0 := le_antisymm (not_lt.mp hpos) hnn
      simp [hz, ev]
  rw [hfg]

lemma psdSqrt_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    psdSqrt A * psdSqrt A = A := by
  unfold psdSqrt
  rw [matPosRpow_mul_matPosRpow hA.1]
  norm_num
  exact matPosRpow_one_eq_self hA

lemma supportProj_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (supportProj A).IsHermitian :=
  (isPSD_matPosRpow hA 0).1

lemma supportProj_idem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    supportProj A * supportProj A = supportProj A := by
  unfold supportProj
  rw [matPosRpow_mul_matPosRpow hA, add_zero]

lemma psdSqrt_mul_pinverseSqrt {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) :
    psdSqrt P * psdPinverseSqrt P = supportProj P := by
  unfold psdSqrt psdPinverseSqrt supportProj
  rw [matPosRpow_mul_matPosRpow hP.1, add_neg_cancel]

lemma pinverseSqrt_mul_psdSqrt {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) :
    psdPinverseSqrt P * psdSqrt P = supportProj P := by
  unfold psdSqrt psdPinverseSqrt supportProj
  rw [matPosRpow_mul_matPosRpow hP.1, neg_add_cancel]

lemma supportProj_mul_self_psd {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) :
    supportProj P * P = P := by
  have h1 := matPosRpow_one_eq_self hP
  unfold supportProj
  have hm := matPosRpow_mul_matPosRpow hP.1 0 1
  rw [zero_add, h1] at hm
  exact hm

/-- Schatten `p`-norm power `‖M‖_p^p = ∑ k, (λ_k(M Mᴴ))^{p/2}` of a matrix `M`. -/
def schattenNormPow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (p : ℝ) : ℝ :=
  let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
  ∑ i : Fin d, (max (hMM.eigenvalues i) 0) ^ (p / 2)

/-- Schatten `p`-norm `‖M‖_p = (∑ k, σ_k(M)^p)^{1/p}` (`p ≥ 1`). -/
def schattenNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (p : ℝ) : ℝ :=
  (schattenNormPow M p) ^ (1 / p)

/-- Spectral / operator `ℓ₂ → ℓ₂` norm `‖M‖_op = max_k √(λ_k(M Mᴴ))`. -/
def opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if hd : 0 < d then
    let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    Real.sqrt (Finset.univ.sup' hne (fun i => max (hMM.eigenvalues i) 0))
  else 0

/-- Quantum root fidelity `F(P, Q) = Tr √(√P Q √P) = ‖√P √Q‖₁` for PSD matrices `P, Q`. -/
def rootFidelity {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  open Classical in
  if IsPSD P ∧ IsPSD Q then
    (Matrix.trace (psdSqrt (psdSqrt P * Q * psdSqrt P))).re
  else 0

lemma schattenNormPow_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (p : ℝ) :
    0 ≤ schattenNormPow M p :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _

lemma schattenNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (p : ℝ) :
    0 ≤ schattenNorm M p :=
  Real.rpow_nonneg (schattenNormPow_nonneg M p) _

lemma opNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ opNorm M := by
  unfold opNorm
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl 0

lemma schattenNormPow_eq_of_unitary_diag {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (μ : Fin d → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hdiag : M * Mᴴ = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) (p : ℝ) :
    schattenNormPow M p = ∑ i : Fin d, (μ i) ^ (p / 2) := by
  unfold schattenNormPow
  let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
  have hsum := (unitary_diag_fun_eq
    (unitary_conjTranspose_mul hMM.eigenvectorUnitary)
    (unitary_mul_conjTranspose hMM.eigenvectorUnitary)
    hU hUU hMM.eigenvalues μ
    ((isHermitian_spectral_eq hMM).symm.trans hdiag)
    (fun t => (max t 0) ^ (p / 2))).2
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_left (hμ i)]

lemma opNorm_sq_eq_of_unitary_diag {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (μ : Fin d → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hdiag : M * Mᴴ = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) :
    (opNorm M) ^ 2 = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ μ := by
  simp only [opNorm, hd, ↓reduceDIte]
  let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hnn_sup : 0 ≤ Finset.univ.sup' hne (fun i => max (hMM.eigenvalues i) 0) :=
    le_trans (le_max_right _ _) (Finset.le_sup' (fun i => max (hMM.eigenvalues i) 0) (Finset.mem_univ ⟨0, hd⟩))
  rw [Real.sq_sqrt hnn_sup]
  have heq_diag := (isHermitian_spectral_eq hMM).symm.trans hdiag
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun i _ => ?_
    rcases unitary_diag_range_eq
      (unitary_conjTranspose_mul hMM.eigenvectorUnitary)
      (unitary_mul_conjTranspose hMM.eigenvectorUnitary)
      hU hUU hMM.eigenvalues μ heq_diag i with ⟨j, hj⟩
    rw [← hj, max_eq_left (hμ j)]
    exact Finset.le_sup' μ (Finset.mem_univ j)
  · refine Finset.sup'_le hne _ fun j _ => ?_
    rcases unitary_diag_range_eq hU hUU
      (unitary_conjTranspose_mul hMM.eigenvectorUnitary)
      (unitary_mul_conjTranspose hMM.eigenvectorUnitary)
      μ hMM.eigenvalues heq_diag.symm j with ⟨i, hi⟩
    have hm : μ j ≤ max (hMM.eigenvalues i) 0 := by rw [hi]; exact le_max_left _ _
    exact le_trans hm (Finset.le_sup' (fun k => max (hMM.eigenvalues k) 0) (Finset.mem_univ i))

lemma rootFidelity_eq_schattenNorm_one {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsPSD P) (hQ : IsPSD Q) :
    rootFidelity P Q = schattenNormPow (psdSqrt P * psdSqrt Q) 1 := by
  classical
  have hcond : IsPSD P ∧ IsPSD Q := ⟨hP, hQ⟩
  unfold rootFidelity
  rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond))]
  have hsqP : (psdSqrt P)ᴴ = psdSqrt P := (isPSD_matPosRpow hP.1 (1 / 2)).1.eq
  have hsqQ : (psdSqrt Q)ᴴ = psdSqrt Q := (isPSD_matPosRpow hQ.1 (1 / 2)).1.eq
  have hQQ : psdSqrt Q * psdSqrt Q = Q := psdSqrt_mul_self hQ
  have hprod : (psdSqrt P * psdSqrt Q) * (psdSqrt P * psdSqrt Q)ᴴ =
      psdSqrt P * Q * psdSqrt P := by
    rw [conjTranspose_mul, hsqP, hsqQ]
    calc
      psdSqrt P * psdSqrt Q * (psdSqrt Q * psdSqrt P)
          = psdSqrt P * (psdSqrt Q * psdSqrt Q) * psdSqrt P := by simp [Matrix.mul_assoc]
      _ = psdSqrt P * Q * psdSqrt P := by rw [hQQ]
  let T := psdSqrt P * psdSqrt Q
  let M := psdSqrt P * Q * psdSqrt P
  have hM : IsPSD M := by
    dsimp [M]; rw [← hprod]; exact isPSD_mul_conjTranspose T
  let hMH := hM.1
  let U : Matrix (Fin d) (Fin d) ℂ := hMH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hMH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hMH.eigenvectorUnitary
  have hspec := isHermitian_spectral_eq hMH
  have hsqrtM : psdSqrt M = U * Matrix.diagonal (fun i =>
      ((if 0 < hMH.eigenvalues i then (hMH.eigenvalues i) ^ (1 / 2 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ :=
    matPosRpow_eq_of_unitary_diag hMH hU hUU hMH.eigenvalues hspec (1 / 2)
  change (Matrix.trace (psdSqrt M)).re = schattenNormPow T 1
  rw [hsqrtM, Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
  have hTdiag : T * Tᴴ = U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ := by
    dsimp [T]; rw [hprod]; exact hspec
  rw [schattenNormPow_eq_of_unitary_diag T hU hUU hMH.eigenvalues (fun i => hM.eigenvalues_nonneg i)
    hTdiag 1]
  simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnn := hM.eigenvalues_nonneg i
  split_ifs with hpos
  · rfl
  · have hz : hMH.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hnn
    rw [hz]; norm_num

lemma rootFidelity_nonneg {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ rootFidelity P Q := by
  classical
  by_cases h : IsPSD P ∧ IsPSD Q
  · rw [rootFidelity_eq_schattenNorm_one h.1 h.2]
    exact schattenNormPow_nonneg _ 1
  · simp [rootFidelity, h]

/-! ## 4. Kronecker Tensor Multiplicativity of PSD, Powers, Schatten Norms, and Fidelity -/

lemma matTensor_diagonal {d₁ d₂ : ℕ} (a : Fin d₁ → ℂ) (b : Fin d₂ → ℂ) :
    Matrix.diagonal a ⊗ₘ Matrix.diagonal b =
      Matrix.diagonal (fun p : Fin (d₁ * d₂) =>
        a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2) := by
  ext p q
  rw [matTensor_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [diagonal_apply_ne _ hpq]
    have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
      fun h => hpq (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [diagonal_apply_ne _ h2, mul_zero]
    · rw [diagonal_apply_ne _ h1, zero_mul]

lemma IsPSD.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊗ₘ B) := by
  have hsqA : (psdSqrt A)ᴴ = psdSqrt A := (isPSD_matPosRpow hA.1 (1 / 2)).1.eq
  have hsqB : (psdSqrt B)ᴴ = psdSqrt B := (isPSD_matPosRpow hB.1 (1 / 2)).1.eq
  have hfac : A ⊗ₘ B = (psdSqrt A ⊗ₘ psdSqrt B) * (psdSqrt A ⊗ₘ psdSqrt B)ᴴ := by
    rw [matTensor_conjTranspose, hsqA, hsqB, matTensor_mul,
      psdSqrt_mul_self hA, psdSqrt_mul_self hB]
  rw [hfac]
  exact isPSD_mul_conjTranspose _

lemma matPosRpow_matTensor {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (s : ℝ) :
    matPosRpow (A ⊗ₘ B) s = matPosRpow A s ⊗ₘ matPosRpow B s := by
  classical
  let hAH := hA.1
  let hBH := hB.1
  let UA : Matrix (Fin d₁) (Fin d₁) ℂ := hAH.eigenvectorUnitary
  let UB : Matrix (Fin d₂) (Fin d₂) ℂ := hBH.eigenvectorUnitary
  have hUA : UAᴴ * UA = 1 := unitary_conjTranspose_mul hAH.eigenvectorUnitary
  have hUUA : UA * UAᴴ = 1 := unitary_mul_conjTranspose hAH.eigenvectorUnitary
  have hUB : UBᴴ * UB = 1 := unitary_conjTranspose_mul hBH.eigenvectorUnitary
  have hUUB : UB * UBᴴ = 1 := unitary_mul_conjTranspose hBH.eigenvectorUnitary
  let U := UA ⊗ₘ UB
  have hU : Uᴴ * U = 1 := by
    dsimp [U]; rw [matTensor_conjTranspose, matTensor_mul, hUA, hUB, matTensor_one]
  have hUU : U * Uᴴ = 1 := by
    dsimp [U]; rw [matTensor_conjTranspose, matTensor_mul, hUUA, hUUB, matTensor_one]
  let μ : Fin (d₁ * d₂) → ℝ := fun p =>
    hAH.eigenvalues (finProdFinEquiv.symm p).1 * hBH.eigenvalues (finProdFinEquiv.symm p).2
  have hdiag : A ⊗ₘ B = U * Matrix.diagonal (fun p => (μ p : ℂ)) * Uᴴ := by
    have hAs := isHermitian_spectral_eq hAH
    have hBs := isHermitian_spectral_eq hBH
    change A ⊗ₘ B = (UA ⊗ₘ UB) * Matrix.diagonal (fun p => (μ p : ℂ)) * (UA ⊗ₘ UB)ᴴ
    conv_lhs => rw [hAs, hBs]
    rw [matTensor_conjTranspose, ← matTensor_mul, ← matTensor_mul, matTensor_diagonal]
    have hfg : (fun p : Fin (d₁ * d₂) =>
        (hAH.eigenvalues (finProdFinEquiv.symm p).1 : ℂ) *
        (hBH.eigenvalues (finProdFinEquiv.symm p).2 : ℂ)) =
        (fun p => (μ p : ℂ)) := by
      ext p; simp [μ]
    rw [hfg]
  rw [matPosRpow_eq_of_unitary_diag (isHermitian_matTensor hAH hBH) hU hUU μ hdiag s,
      matPosRpow_eq_of_unitary_diag hAH hUA hUUA hAH.eigenvalues (isHermitian_spectral_eq hAH) s,
      matPosRpow_eq_of_unitary_diag hBH hUB hUUB hBH.eigenvalues (isHermitian_spectral_eq hBH) s]
  dsimp only [U]
  rw [matTensor_conjTranspose, ← matTensor_mul, ← matTensor_mul, matTensor_diagonal]
  have hfg2 : (fun p : Fin (d₁ * d₂) =>
      ((if 0 < μ p then (μ p) ^ s else 0 : ℝ) : ℂ)) =
      (fun p : Fin (d₁ * d₂) =>
        ((if 0 < hAH.eigenvalues (finProdFinEquiv.symm p).1 then
            (hAH.eigenvalues (finProdFinEquiv.symm p).1) ^ s else 0 : ℝ) : ℂ) *
        ((if 0 < hBH.eigenvalues (finProdFinEquiv.symm p).2 then
            (hBH.eigenvalues (finProdFinEquiv.symm p).2) ^ s else 0 : ℝ) : ℂ)) := by
    ext p
    dsimp only [μ]
    have hi_nn := hA.eigenvalues_nonneg (finProdFinEquiv.symm p).1
    have hj_nn := hB.eigenvalues_nonneg (finProdFinEquiv.symm p).2
    by_cases hi : 0 < hAH.eigenvalues (finProdFinEquiv.symm p).1
    · by_cases hj : 0 < hBH.eigenvalues (finProdFinEquiv.symm p).2
      · have hij : 0 < hAH.eigenvalues (finProdFinEquiv.symm p).1 *
            hBH.eigenvalues (finProdFinEquiv.symm p).2 := mul_pos hi hj
        simp only [hi, hj, hij, ↓reduceIte, ← Complex.ofReal_mul, Real.mul_rpow hi_nn hj_nn]
      · have hz : hBH.eigenvalues (finProdFinEquiv.symm p).2 = 0 :=
          le_antisymm (not_lt.mp hj) hj_nn
        have hprod0 : ¬ 0 < hAH.eigenvalues (finProdFinEquiv.symm p).1 *
            hBH.eigenvalues (finProdFinEquiv.symm p).2 := by
          rw [hz, mul_zero]; exact lt_irrefl 0
        simp only [hj, hprod0, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · have hz : hAH.eigenvalues (finProdFinEquiv.symm p).1 = 0 :=
        le_antisymm (not_lt.mp hi) hi_nn
      have hprod0 : ¬ 0 < hAH.eigenvalues (finProdFinEquiv.symm p).1 *
          hBH.eigenvalues (finProdFinEquiv.symm p).2 := by
        rw [hz, zero_mul]; exact lt_irrefl 0
      simp only [hi, hprod0, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  rw [hfg2]

lemma schattenNormPow_matTensor {d₁ d₂ : ℕ}
    (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (M₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (p : ℝ) :
    schattenNormPow (M₁ ⊗ₘ M₂) p = schattenNormPow M₁ p * schattenNormPow M₂ p := by
  let h₁ := (isPSD_mul_conjTranspose M₁)
  let h₂ := (isPSD_mul_conjTranspose M₂)
  let h₁H := h₁.1
  let h₂H := h₂.1
  let U₁ : Matrix (Fin d₁) (Fin d₁) ℂ := h₁H.eigenvectorUnitary
  let U₂ : Matrix (Fin d₂) (Fin d₂) ℂ := h₂H.eigenvectorUnitary
  have hU₁ : U₁ᴴ * U₁ = 1 := unitary_conjTranspose_mul h₁H.eigenvectorUnitary
  have hUU₁ : U₁ * U₁ᴴ = 1 := unitary_mul_conjTranspose h₁H.eigenvectorUnitary
  have hU₂ : U₂ᴴ * U₂ = 1 := unitary_conjTranspose_mul h₂H.eigenvectorUnitary
  have hUU₂ : U₂ * U₂ᴴ = 1 := unitary_mul_conjTranspose h₂H.eigenvectorUnitary
  let U := U₁ ⊗ₘ U₂
  have hU : Uᴴ * U = 1 := by
    dsimp [U]; rw [matTensor_conjTranspose, matTensor_mul, hU₁, hU₂, matTensor_one]
  have hUU : U * Uᴴ = 1 := by
    dsimp [U]; rw [matTensor_conjTranspose, matTensor_mul, hUU₁, hUU₂, matTensor_one]
  let μ : Fin (d₁ * d₂) → ℝ := fun q =>
    h₁H.eigenvalues (finProdFinEquiv.symm q).1 * h₂H.eigenvalues (finProdFinEquiv.symm q).2
  have hμ : ∀ q, 0 ≤ μ q := fun q =>
    mul_nonneg (h₁.eigenvalues_nonneg _) (h₂.eigenvalues_nonneg _)
  have hdiag : (M₁ ⊗ₘ M₂) * (M₁ ⊗ₘ M₂)ᴴ =
      U * Matrix.diagonal (fun q => (μ q : ℂ)) * Uᴴ := by
    rw [matTensor_conjTranspose, matTensor_mul]
    have hs₁ := isHermitian_spectral_eq h₁H
    have hs₂ := isHermitian_spectral_eq h₂H
    change (M₁ * M₁ᴴ) ⊗ₘ (M₂ * M₂ᴴ) = (U₁ ⊗ₘ U₂) * Matrix.diagonal (fun q => (μ q : ℂ)) * (U₁ ⊗ₘ U₂)ᴴ
    conv_lhs => rw [hs₁, hs₂]
    rw [matTensor_conjTranspose, ← matTensor_mul, ← matTensor_mul, matTensor_diagonal]
    have hfg : (fun q : Fin (d₁ * d₂) =>
        (h₁H.eigenvalues (finProdFinEquiv.symm q).1 : ℂ) *
        (h₂H.eigenvalues (finProdFinEquiv.symm q).2 : ℂ)) =
        (fun q => (μ q : ℂ)) := by
      ext q; simp [μ]
    rw [hfg]
  rw [schattenNormPow_eq_of_unitary_diag (M₁ ⊗ₘ M₂) hU hUU μ hμ hdiag p,
      schattenNormPow_eq_of_unitary_diag M₁ hU₁ hUU₁ h₁H.eigenvalues h₁.eigenvalues_nonneg
        (isHermitian_spectral_eq h₁H) p,
      schattenNormPow_eq_of_unitary_diag M₂ hU₂ hUU₂ h₂H.eigenvalues h₂.eigenvalues_nonneg
        (isHermitian_spectral_eq h₂H) p]
  rw [← finProdFinEquiv.sum_comp]
  simp only [μ, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Real.mul_rpow (h₁.eigenvalues_nonneg i) (h₂.eigenvalues_nonneg j)

lemma rootFidelity_matTensor {d₁ d₂ : ℕ}
    {P₁ Q₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {P₂ Q₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hP₁ : IsPSD P₁) (hQ₁ : IsPSD Q₁) (hP₂ : IsPSD P₂) (hQ₂ : IsPSD Q₂) :
    rootFidelity (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂) = rootFidelity P₁ Q₁ * rootFidelity P₂ Q₂ := by
  rw [rootFidelity_eq_schattenNorm_one (hP₁.matTensor hP₂) (hQ₁.matTensor hQ₂),
      rootFidelity_eq_schattenNorm_one hP₁ hQ₁,
      rootFidelity_eq_schattenNorm_one hP₂ hQ₂]
  unfold psdSqrt
  rw [matPosRpow_matTensor hP₁ hP₂, matPosRpow_matTensor hQ₁ hQ₂,
      matTensor_mul, schattenNormPow_matTensor]

/-! ## 5. Uhlmann / Rectangular Contraction Variational Theorem & CPTP Data Processing -/

lemma loewner_factor_contraction {d m : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsPSD P) {R : Matrix (Fin d) (Fin m) ℂ} (hR : R * Rᴴ ≼ₗ P) :
    ∃ K : Matrix (Fin d) (Fin m) ℂ,
      R = psdSqrt P * K ∧ K * Kᴴ ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨psdPinverseSqrt P * R, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, psdSqrt_mul_pinverseSqrt hP]
    let Q := (1 : Matrix (Fin d) (Fin d) ℂ) - supportProj P
    have hQH : Q.IsHermitian := isHermitian_one.sub (supportProj_isHermitian hP.1)
    have hQP : Q * P = 0 := by
      dsimp [Q]
      rw [Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self_psd hP, sub_self]
    have hQPQ : Q * P * Q = 0 := by rw [hQP, Matrix.zero_mul]
    have hQR_zero : Q * R = 0 := by
      ext i j
      have hle : (vecQuad (Q * (R * Rᴴ) * Qᴴ) (Pi.single i 1)).re ≤
          (vecQuad (Q * P * Qᴴ) (Pi.single i 1)).re := by
        have hdiff : IsPSD (Q * P * Qᴴ - Q * (R * Rᴴ) * Qᴴ) := by
          have heq : Q * P * Qᴴ - Q * (R * Rᴴ) * Qᴴ = Q * (P - R * Rᴴ) * Qᴴ := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
          rw [heq]
          exact hR.conj Q
        have hv := hdiff.2 (Pi.single i 1)
        rw [vecQuad_sub, Complex.sub_re] at hv
        linarith
      rw [hQH.eq, hQPQ, vecQuad_zero, Complex.zero_re] at hle
      have hge := (isPSD_mul_conjTranspose (Q * R)).diag_re_nonneg i
      have hdiag_eq : ((Q * R) * (Q * R)ᴴ) i i = vecQuad (Q * (R * Rᴴ) * Q) (Pi.single i 1) := by
        rw [vecQuad_stdBasis, conjTranspose_mul, hQH.eq]
        simp [Matrix.mul_assoc]
      rw [← hdiag_eq] at hle
      have hsum0 : ((Q * R * (Q * R)ᴴ) i i).re = 0 := le_antisymm hle hge
      have hexp : ((Q * R * (Q * R)ᴴ) i i).re = ∑ k : Fin m, Complex.normSq ((Q * R) i k) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
          self_mul_conj_eq_normSq, Complex.ofReal_re]
      rw [hexp] at hsum0
      have hkj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp
        hsum0 j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hkj
    have hsub : R - supportProj P * R = Q * R := by
      dsimp [Q]; rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hQR_zero] at hsub
    exact sub_eq_zero.mp hsub
  · have hPinH : (psdPinverseSqrt P).IsHermitian := (isPSD_matPosRpow hP.1 (- (1 / 2))).1
    have hle1 : (psdPinverseSqrt P * R) * (psdPinverseSqrt P * R)ᴴ ≼ₗ
        psdPinverseSqrt P * P * (psdPinverseSqrt P)ᴴ := by
      have heq : psdPinverseSqrt P * P * (psdPinverseSqrt P)ᴴ -
          (psdPinverseSqrt P * R) * (psdPinverseSqrt P * R)ᴴ =
          psdPinverseSqrt P * (P - R * Rᴴ) * (psdPinverseSqrt P)ᴴ := by
        rw [conjTranspose_mul]
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [LoewnerLE, heq]
      exact hR.conj (psdPinverseSqrt P)
    have hPinP : psdPinverseSqrt P * P * (psdPinverseSqrt P)ᴴ = supportProj P := by
      rw [hPinH.eq]
      have hmid : psdPinverseSqrt P * (psdSqrt P * psdSqrt P) * psdPinverseSqrt P =
          supportProj P := by
        calc
          psdPinverseSqrt P * (psdSqrt P * psdSqrt P) * psdPinverseSqrt P
              = (psdPinverseSqrt P * psdSqrt P) * (psdSqrt P * psdPinverseSqrt P) := by
                simp [Matrix.mul_assoc]
          _ = supportProj P * supportProj P := by
                rw [pinverseSqrt_mul_psdSqrt hP, psdSqrt_mul_pinverseSqrt hP]
          _ = supportProj P := supportProj_idem hP.1
      rwa [psdSqrt_mul_self hP] at hmid
    rw [hPinP] at hle1
    refine hle1.trans ?_
    unfold LoewnerLE
    have hQ : (1 - supportProj P) = (1 - supportProj P) * (1 - supportProj P)ᴴ := by
      have hH := isHermitian_one.sub (supportProj_isHermitian hP.1)
      rw [hH.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
        supportProj_idem hP.1]
      ext i j
      simp
    rw [hQ]
    exact isPSD_mul_conjTranspose _

lemma normSqVec_contraction_le {d m : ℕ} {K : Matrix (Fin d) (Fin m) ℂ}
    (hK : K * Kᴴ ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ)) (v : Fin d → ℂ) :
    normSqVec (Kᴴ *ᵥ v) ≤ normSqVec v := by
  have hv := hK.2 v
  rw [vecQuad_sub, Complex.sub_re, vecQuad_one_eq_normSqVec] at hv
  have hKquad : (vecQuad (K * Kᴴ) v).re = normSqVec (Kᴴ *ᵥ v) := by
    have h1 : K * Kᴴ = K * (1 : Matrix (Fin m) (Fin m) ℂ) * Kᴴ := by simp
    rw [h1, vecQuad_conj, vecQuad_one_eq_normSqVec]
  rw [hKquad] at hv
  linarith

/-- If `K * Kᴴ ≼ₗ I_d` (rectangular contraction), then `K` is also a forward contraction
    `‖K *ᵥ w‖₂² ≤ ‖w‖₂²` for every `w : Fin m → ℂ`. -/
lemma normSqVec_forward_contraction_le {d m : ℕ} {K : Matrix (Fin d) (Fin m) ℂ}
    (hK : K * Kᴴ ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ)) (w : Fin m → ℂ) :
    normSqVec (K *ᵥ w) ≤ normSqVec w := by
  by_cases h0 : normSqVec (K *ᵥ w) = 0
  · rw [h0]; exact normSqVec_nonneg w
  · have hpos : 0 < normSqVec (K *ᵥ w) := lt_of_le_of_ne (normSqVec_nonneg _) (Ne.symm h0)
    have hcs := normSq_innerVec_le (Kᴴ *ᵥ (K *ᵥ w)) w
    rw [← innerVec_mulVec K (K *ᵥ w) w, innerVec_self] at hcs
    have hns : Complex.normSq (normSqVec (K *ᵥ w) : ℂ) = (normSqVec (K *ᵥ w)) ^ 2 := by
      rw [Complex.normSq_ofReal]; ring
    rw [hns] at hcs
    have hb := normSqVec_contraction_le hK (K *ᵥ w)
    have hle : (normSqVec (K *ᵥ w)) ^ 2 ≤ normSqVec (K *ᵥ w) * normSqVec w :=
      le_trans hcs (mul_le_mul_of_nonneg_right hb (normSqVec_nonneg w))
    have hle' : normSqVec (K *ᵥ w) * normSqVec (K *ᵥ w) ≤ normSqVec (K *ᵥ w) * normSqVec w := by
      simpa [sq] using hle
    exact le_of_mul_le_mul_left hle' hpos

/-- Fundamental rectangular contraction upper bound for quantum root fidelity:
    whenever `R, S ∈ M_{d × m}(ℂ)` satisfy `R Rᴴ ≼ₗ P` and `S Sᴴ ≼ₗ Q` (`IsPSD P`, `IsPSD Q`),
    `‖Tr(Rᴴ S)‖ ≤ rootFidelity P Q`. -/
theorem norm_trace_le_rootFidelity_of_loewner {d m : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) (hQ : IsPSD Q)
    {R S : Matrix (Fin d) (Fin m) ℂ}
    (hR : R * Rᴴ ≼ₗ P) (hS : S * Sᴴ ≼ₗ Q) :
    ‖Matrix.trace (Rᴴ * S)‖ ≤ rootFidelity P Q := by
  rcases loewner_factor_contraction hP hR with ⟨K₁, rfl, hK₁⟩
  rcases loewner_factor_contraction hQ hS with ⟨K₂, rfl, hK₂⟩
  rw [rootFidelity_eq_schattenNorm_one hP hQ]
  let T : Matrix (Fin d) (Fin d) ℂ := psdSqrt P * psdSqrt Q
  have hsqP : (psdSqrt P)ᴴ = psdSqrt P := (isPSD_matPosRpow hP.1 (1 / 2)).1.eq
  have htr_eq : Matrix.trace ((psdSqrt P * K₁)ᴴ * (psdSqrt Q * K₂)) =
      Matrix.trace ((K₂ * K₁ᴴ) * T) := by
    rw [conjTranspose_mul, hsqP]
    calc
      Matrix.trace (K₁ᴴ * psdSqrt P * (psdSqrt Q * K₂))
          = Matrix.trace (K₁ᴴ * (T * K₂)) := by simp [T, Matrix.mul_assoc]
      _ = Matrix.trace ((T * K₂) * K₁ᴴ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((K₂ * K₁ᴴ) * T) := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm T (K₂ * K₁ᴴ)]
  rw [htr_eq]
  let hTT : (T * Tᴴ).IsHermitian := (isPSD_mul_conjTranspose T).1
  let U : Matrix (Fin d) (Fin d) ℂ := hTT.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hTT.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hTT.eigenvectorUnitary
  let W : Matrix (Fin d) (Fin d) ℂ := K₂ * K₁ᴴ
  have htrU : Matrix.trace (W * T) = Matrix.trace ((Uᴴ * W * U) * (Uᴴ * T * U)) := by
    calc
      Matrix.trace (W * T)
          = Matrix.trace (W * (U * Uᴴ) * T * (U * Uᴴ)) := by rw [hUU]; simp
      _ = Matrix.trace (Uᴴ * W * U * (Uᴴ * T * U)) := by
            have hc := Matrix.trace_mul_comm (W * U * (Uᴴ * T * U)) Uᴴ
            simpa [Matrix.mul_assoc] using hc
  rw [htrU]
  let A := Uᴴ * W * U
  let B := Uᴴ * T * U
  have hexp : Matrix.trace (A * B) =
      ∑ i : Fin d, innerVec (fun j => star (B i j)) (fun j => A j i) := by
    rw [Matrix.trace_mul_comm A B]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, innerVec, dotProduct,
      Pi.star_apply, star_star]
  rw [hexp]
  refine le_trans (norm_sum_le Finset.univ _) ?_
  unfold schattenNormPow
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (norm_innerVec_le _ _) ?_
  have hcol : normVec (fun j => A j i) ≤ 1 := by
    have hvec : (fun j => A j i) = A *ᵥ Pi.single i 1 := by
      ext j
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i))
    rw [hvec]
    let u_i : Fin d → ℂ := U *ᵥ Pi.single i 1
    have hu_norm : normSqVec u_i = 1 := by
      rw [← innerVec_self_re, innerVec_mulVec]
      have hUu : Uᴴ *ᵥ u_i = Pi.single i 1 := by
        dsimp [u_i]; rw [mulVec_mulVec, hU, one_mulVec]
      rw [hUu, innerVec_self_re]
      simp [normSqVec, Finset.sum_eq_single i]
    have hAv : A *ᵥ Pi.single i 1 = Uᴴ *ᵥ (K₂ *ᵥ (K₁ᴴ *ᵥ u_i)) := by
      dsimp [A, W, u_i]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hAv]
    have hUiso : ∀ x : Fin d → ℂ, normSqVec (Uᴴ *ᵥ x) = normSqVec x := by
      intro x
      rw [← innerVec_self_re, innerVec_mulVec, conjTranspose_conjTranspose,
        mulVec_mulVec, hUU, one_mulVec, innerVec_self_re]
    have hsq1 : normSqVec (Uᴴ *ᵥ (K₂ *ᵥ (K₁ᴴ *ᵥ u_i))) ≤ 1 := by
      rw [hUiso]
      refine le_trans (normSqVec_forward_contraction_le hK₂ _) ?_
      refine le_trans (normSqVec_contraction_le hK₁ u_i) ?_
      rw [hu_norm]
    have hrt := Real.sqrt_le_sqrt hsq1
    simpa [normVec] using hrt
  have hrow : normVec (fun j => star (B i j)) = (max (hTT.eigenvalues i) 0) ^ ((1 : ℝ) / 2) := by
    have hstar_norm : normVec (fun j => star (B i j)) = normVec (fun j => B i j) := by
      simp [normVec, normSqVec]
    rw [hstar_norm]
    have hBB : (B * Bᴴ) i i = (hTT.eigenvalues i : ℂ) := by
      dsimp [B]
      have h1 : (Uᴴ * T * U) * (Uᴴ * T * U)ᴴ = Uᴴ * (T * Tᴴ) * U := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose]
        calc
          Uᴴ * T * U * (Uᴴ * (Tᴴ * U))
              = Uᴴ * T * (U * Uᴴ) * Tᴴ * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * (T * Tᴴ) * U := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [h1]
      conv_lhs => rw [isHermitian_spectral_eq hTT]
      have h2 : Uᴴ * (U * Matrix.diagonal (fun k => (hTT.eigenvalues k : ℂ)) * Uᴴ) * U =
          Matrix.diagonal (fun k => (hTT.eigenvalues k : ℂ)) := by
        calc
          Uᴴ * (U * Matrix.diagonal (fun k => (hTT.eigenvalues k : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * Matrix.diagonal (fun k => (hTT.eigenvalues k : ℂ)) * (Uᴴ * U) := by
                  simp [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (hTT.eigenvalues k : ℂ)) := by
                  rw [hU, Matrix.one_mul, Matrix.mul_one]
      rw [h2, diagonal_apply_eq]
    have hrow_sq : normSqVec (fun j => B i j) = hTT.eigenvalues i := by
      have hre := congrArg Complex.re hBB
      simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        self_mul_conj_eq_normSq, Complex.ofReal_re] at hre
      exact hre
    have hnn : 0 ≤ hTT.eigenvalues i := (isPSD_mul_conjTranspose T).eigenvalues_nonneg i
    rw [normVec, hrow_sq, max_eq_left hnn, Real.sqrt_eq_rpow]
  rw [hrow, mul_comm]
  calc
    normVec (fun j => A j i) * (max (hTT.eigenvalues i) 0) ^ ((1 : ℝ) / 2)
        ≤ 1 * (max (hTT.eigenvalues i) 0) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hcol (Real.rpow_nonneg (le_max_right _ _) _)
    _ = (max (hTT.eigenvalues i) 0) ^ ((1 : ℝ) / 2) := one_mul _

/-- Attainment of quantum root fidelity by square-matrix contraction factors `R, S ∈ M_d(ℂ)`
    with `R Rᴴ ≼ₗ P` and `S Sᴴ = Q` (and `(Tr(Rᴴ S)).re = rootFidelity P Q`). -/
theorem exists_contraction_factors_rootFidelity {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) (hQ : IsPSD Q) :
    ∃ R S : Matrix (Fin d) (Fin d) ℂ,
      R * Rᴴ ≼ₗ P ∧ S * Sᴴ = Q ∧ (Matrix.trace (Rᴴ * S)).re = rootFidelity P Q := by
  let T : Matrix (Fin d) (Fin d) ℂ := psdSqrt P * psdSqrt Q
  let hTT : (T * Tᴴ).IsHermitian := (isPSD_mul_conjTranspose T).1
  let U : Matrix (Fin d) (Fin d) ℂ := hTT.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hTT.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hTT.eigenvectorUnitary
  let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * T
  let evTT : Fin d → ℝ := hTT.eigenvalues
  have hBB : B * Bᴴ = Matrix.diagonal (fun i => (evTT i : ℂ)) := by
    dsimp [B]
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hspec : T * Tᴴ = U * Matrix.diagonal (fun i => (evTT i : ℂ)) * Uᴴ :=
      isHermitian_spectral_eq hTT
    calc
      Uᴴ * T * (Tᴴ * U) = Uᴴ * (T * Tᴴ) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (evTT i : ℂ)) * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (evTT i : ℂ)) * (Uᴴ * U) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (evTT i : ℂ)) := by
            rw [hU, Matrix.one_mul, Matrix.mul_one]
  let V₀ : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun j i =>
      if 0 < hTT.eigenvalues i then
        star (B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ)
      else 0
  have hVHV_le : V₀ᴴ * V₀ ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hVHV : V₀ᴴ * V₀ =
        Matrix.diagonal (fun i => ((if 0 < hTT.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      ext i k
      simp only [Matrix.mul_apply, conjTranspose_apply, V₀, Matrix.of_apply]
      by_cases hi : 0 < hTT.eigenvalues i
      · by_cases hk : 0 < hTT.eigenvalues k
        · simp only [hi, hk, ↓reduceIte]
          have hstar_term : ∀ j : Fin d,
              star (star (B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ)) =
                B i j / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) := by
            intro j
            rw [star_div₀, star_star]
            congr 1
            rw [RCLike.star_def, Complex.conj_ofReal]
          simp_rw [hstar_term]
          have hsum : (∑ j : Fin d,
              B i j / (Real.sqrt (hTT.eigenvalues i) : ℂ) *
                (star (B k j) / (Real.sqrt (hTT.eigenvalues k) : ℂ))) =
              ((B * Bᴴ) i k) /
                ((Real.sqrt (hTT.eigenvalues i) : ℂ) * (Real.sqrt (hTT.eigenvalues k) : ℂ)) := by
            simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsum, hBB]
          by_cases hik : i = k
          · subst hik
            simp only [diagonal_apply_eq, hi, ↓reduceIte, Complex.ofReal_one]
            have hsq : (Real.sqrt (hTT.eigenvalues i) : ℂ) * (Real.sqrt (hTT.eigenvalues i) : ℂ) =
                (evTT i : ℂ) := by
              dsimp [evTT]
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hi)]
            rw [hsq]
            exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hi))
          · rw [diagonal_apply_ne _ hik, diagonal_apply_ne _ hik, zero_div]
        · simp only [hi, hk, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          have hik : i ≠ k := fun h => hk (h ▸ hi)
          rw [diagonal_apply_ne _ hik]
      · simp only [hi, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
        by_cases hik : i = k
        · subst hik; simp [hi]
        · rw [diagonal_apply_ne _ hik]
    rw [hVHV]
    unfold LoewnerLE
    have hdiff : (1 : Matrix (Fin d) (Fin d) ℂ) -
        Matrix.diagonal (fun i => ((if 0 < hTT.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((if 0 < hTT.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) := by
      ext i k
      by_cases hik : i = k
      · subst hik; simp; split_ifs <;> simp
      · simp [Matrix.one_apply_ne hik, diagonal_apply_ne _ hik]
    rw [hdiff]
    exact isPSD_diagonal_of_nonneg _ (fun i => by split_ifs <;> norm_num)
  let W : Matrix (Fin d) (Fin d) ℂ := V₀ * Uᴴ
  let R : Matrix (Fin d) (Fin d) ℂ := psdSqrt P * Wᴴ
  let S : Matrix (Fin d) (Fin d) ℂ := psdSqrt Q
  have hsqP : (psdSqrt P)ᴴ = psdSqrt P := (isPSD_matPosRpow hP.1 (1 / 2)).1.eq
  have hsqQ : (psdSqrt Q)ᴴ = psdSqrt Q := (isPSD_matPosRpow hQ.1 (1 / 2)).1.eq
  refine ⟨R, S, ?_, ?_, ?_⟩
  · have hWW : Wᴴ * W ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      unfold LoewnerLE
      have heq : (1 : Matrix (Fin d) (Fin d) ℂ) - Wᴴ * W =
          U * (1 - V₀ᴴ * V₀) * Uᴴ := by
        dsimp [W]
        rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, hUU]
        simp [Matrix.mul_assoc]
      rw [heq]
      exact hVHV_le.conj U
    unfold LoewnerLE
    have heq : P - R * Rᴴ = psdSqrt P * (1 - Wᴴ * W) * (psdSqrt P)ᴴ := by
      have hrhs : psdSqrt P * (1 - Wᴴ * W) * (psdSqrt P)ᴴ =
          psdSqrt P * psdSqrt P - R * Rᴴ := by
        dsimp [R, W]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, hsqP, Matrix.mul_assoc]
      rw [hrhs, psdSqrt_mul_self hP]
    rw [heq]
    exact hWW.conj (psdSqrt P)
  · dsimp [S]; rw [hsqQ, psdSqrt_mul_self hQ]
  · rw [rootFidelity_eq_schattenNorm_one hP hQ]
    have htr : Matrix.trace (Rᴴ * S) = Matrix.trace (V₀ * B) := by
      dsimp [R, S, W, B, T]
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hsqP]
      simp [Matrix.mul_assoc]
    rw [htr]
    unfold schattenNormPow
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V₀, Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ hTT.eigenvalues i := (isPSD_mul_conjTranspose T).eigenvalues_nonneg i
    rw [max_eq_left hnn]
    by_cases hi : 0 < hTT.eigenvalues i
    · simp only [hi, ↓reduceIte]
      have hrow_sum : (∑ j : Fin d,
          (star (B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) * B i j).re) =
          ((B * Bᴴ) i i).re / Real.sqrt (hTT.eigenvalues i) := by
        have hterm_eq : ∀ j : Fin d,
            (star (B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) * B i j).re =
              Complex.normSq (B i j) / Real.sqrt (hTT.eigenvalues i) := by
          intro j
          have hc : star (B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) * B i j =
              ((Complex.normSq (B i j) / Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) := by
            calc
              star (B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) * B i j
                  = (star (B i j) * B i j) / ((Real.sqrt (hTT.eigenvalues i) : ℝ) : ℂ) :=
                    div_mul_eq_mul_div _ _ _
              _ = _ := by rw [conj_mul_self_eq_normSq, Complex.ofReal_div]
          rw [hc, Complex.ofReal_re]
        simp_rw [hterm_eq, ← Finset.sum_div]
        congr 1
        simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
          self_mul_conj_eq_normSq, Complex.ofReal_re]
      rw [hrow_sum, hBB, diagonal_apply_eq, Complex.ofReal_re]
      dsimp [evTT]
      rw [Real.div_sqrt, Real.sqrt_eq_rpow]
    · simp only [hi, ↓reduceIte, zero_mul, Complex.zero_re, Finset.sum_const_zero]
      have hz : hTT.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) hnn
      rw [hz]; norm_num

/-- Loewner monotonicity of quantum root fidelity:
    `0 ≼ₗ P₁ ≼ₗ P₂` and `0 ≼ₗ Q₁ ≼ₗ Q₂` imply `rootFidelity P₁ Q₁ ≤ rootFidelity P₂ Q₂`. -/
theorem rootFidelity_mono_loewner {d : ℕ}
    {P₁ P₂ Q₁ Q₂ : Matrix (Fin d) (Fin d) ℂ}
    (hP₁ : IsPSD P₁) (hP₂ : IsPSD P₂) (hQ₁ : IsPSD Q₁) (hQ₂ : IsPSD Q₂)
    (hP : P₁ ≼ₗ P₂) (hQ : Q₁ ≼ₗ Q₂) :
    rootFidelity P₁ Q₁ ≤ rootFidelity P₂ Q₂ := by
  rcases exists_contraction_factors_rootFidelity hP₁ hQ₁ with ⟨R, S, hR, hS, htr⟩
  have hR₂ : R * Rᴴ ≼ₗ P₂ := hR.trans hP
  have hS₂ : S * Sᴴ ≼ₗ Q₂ := by rw [hS]; exact hQ
  have hub := norm_trace_le_rootFidelity_of_loewner hP₂ hQ₂ hR₂ hS₂
  rw [← htr]
  exact le_trans (Complex.re_le_norm _) hub

/-- Positive scalar homogeneity of quantum root fidelity:
    `rootFidelity (a • P) (b • Q) = √(a * b) * rootFidelity P Q` for `a, b ≥ 0`. -/
theorem rootFidelity_smul_real {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) (hQ : IsPSD Q) :
    rootFidelity ((a : ℂ) • P) ((b : ℂ) • Q) = Real.sqrt (a * b) * rootFidelity P Q := by
  have hconj_real : ∀ (c : ℝ) (M : Matrix (Fin d) (Fin d) ℂ),
      ((c : ℂ) • M)ᴴ = (c : ℂ) • Mᴴ := by
    intro c M
    ext i j
    simp [conjTranspose_apply]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Complex.ofReal_zero, zero_smul, zero_mul, Real.sqrt_zero]
    rcases exists_contraction_factors_rootFidelity (isPSD_zero d) (hQ.smul_real hb) with
      ⟨R, S, hR, _, htr⟩
    have hR0 : R = 0 := by
      ext i j
      have hv := hR.2 (Pi.single i 1)
      rw [vecQuad_sub, vecQuad_zero, zero_sub, Complex.neg_re, vecQuad_stdBasis] at hv
      have hexp : ((R * Rᴴ) i i).re = ∑ k : Fin d, Complex.normSq (R i k) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
          self_mul_conj_eq_normSq, Complex.ofReal_re]
      rw [hexp] at hv
      have hsum0 : (∑ k : Fin d, Complex.normSq (R i k)) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Complex.normSq_nonneg _)).mp hsum0 j (Finset.mem_univ j))
    rw [← htr, hR0]; simp
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [Complex.ofReal_zero, zero_smul, mul_zero, Real.sqrt_zero, zero_mul]
      rcases exists_contraction_factors_rootFidelity (hP.smul_real ha) (isPSD_zero d) with
        ⟨R, S, _, hS, htr⟩
      have hS0 : S = 0 := by
        ext i j
        have hii := congrArg (fun M => (M i i).re) hS
        simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
          self_mul_conj_eq_normSq, Complex.ofReal_re, Matrix.zero_apply, Complex.zero_re] at hii
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => Complex.normSq_nonneg _)).mp hii j (Finset.mem_univ j))
      rw [← htr, hS0]; simp
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      apply le_antisymm
      · rcases exists_contraction_factors_rootFidelity (hP.smul_real ha) (hQ.smul_real hb) with
          ⟨R, S, hR, hS, htr⟩
        let ca : ℝ := (Real.sqrt a)⁻¹
        let cb : ℝ := (Real.sqrt b)⁻¹
        let R₁ : Matrix (Fin d) (Fin d) ℂ := (ca : ℂ) • R
        let S₁ : Matrix (Fin d) (Fin d) ℂ := (cb : ℂ) • S
        have hca2 : ca * ca = a⁻¹ := by
          dsimp [ca]; rw [← mul_inv, Real.mul_self_sqrt ha]
        have hcb2 : cb * cb = b⁻¹ := by
          dsimp [cb]; rw [← mul_inv, Real.mul_self_sqrt hb]
        have hR₁ : R₁ * R₁ᴴ ≼ₗ P := by
          have h1 : P - R₁ * R₁ᴴ = ((a⁻¹ : ℝ) : ℂ) • ((a : ℂ) • P - R * Rᴴ) := by
            change P - ((ca : ℂ) • R) * ((ca : ℂ) • R)ᴴ = _
            rw [hconj_real ca R, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              ← Complex.ofReal_mul, hca2, smul_sub, smul_smul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ ha0, Complex.ofReal_one, one_smul]
          rw [LoewnerLE, h1]
          exact hR.smul_real (inv_nonneg.mpr ha)
        have hS₁ : S₁ * S₁ᴴ ≼ₗ Q := by
          have h1 : S₁ * S₁ᴴ = Q := by
            change ((cb : ℂ) • S) * ((cb : ℂ) • S)ᴴ = Q
            rw [hconj_real cb S, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              ← Complex.ofReal_mul, hcb2, hS, smul_smul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ hb0, Complex.ofReal_one, one_smul]
          rw [h1]; exact LoewnerLE.refl Q
        have hub := norm_trace_le_rootFidelity_of_loewner hP hQ hR₁ hS₁
        have hcab : ca * cb = (Real.sqrt (a * b))⁻¹ := by
          dsimp [ca, cb]; rw [← mul_inv, ← Real.sqrt_mul ha]
        have htr₁ : Matrix.trace (R₁ᴴ * S₁) =
            (((Real.sqrt (a * b))⁻¹ : ℝ) : ℂ) * Matrix.trace (Rᴴ * S) := by
          change Matrix.trace (((ca : ℂ) • R)ᴴ * ((cb : ℂ) • S)) = _
          rw [hconj_real ca R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
            smul_eq_mul, ← Complex.ofReal_mul, hcab]
        rw [htr₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hub
        have hpos_rt : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos hap hbp)
        have hub' : ‖Matrix.trace (Rᴴ * S)‖ ≤ Real.sqrt (a * b) * rootFidelity P Q := by
          have hmul := mul_le_mul_of_nonneg_left hub (le_of_lt hpos_rt)
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos_rt), one_mul] at hmul
        rw [← htr]
        exact le_trans (Complex.re_le_norm _) hub'
      · rcases exists_contraction_factors_rootFidelity hP hQ with ⟨R, S, hR, hS, htr⟩
        let ca : ℝ := Real.sqrt a
        let cb : ℝ := Real.sqrt b
        let R' : Matrix (Fin d) (Fin d) ℂ := (ca : ℂ) • R
        let S' : Matrix (Fin d) (Fin d) ℂ := (cb : ℂ) • S
        have hR' : R' * R'ᴴ ≼ₗ (a : ℂ) • P := by
          have h1 : (a : ℂ) • P - R' * R'ᴴ = (a : ℂ) • (P - R * Rᴴ) := by
            change (a : ℂ) • P - ((ca : ℂ) • R) * ((ca : ℂ) • R)ᴴ = _
            rw [hconj_real ca R, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              ← Complex.ofReal_mul, Real.mul_self_sqrt ha, smul_sub]
          rw [LoewnerLE, h1]
          exact hR.smul_real ha
        have hS' : S' * S'ᴴ ≼ₗ (b : ℂ) • Q := by
          have h1 : S' * S'ᴴ = (b : ℂ) • Q := by
            change ((cb : ℂ) • S) * ((cb : ℂ) • S)ᴴ = _
            rw [hconj_real cb S, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              ← Complex.ofReal_mul, Real.mul_self_sqrt hb, hS]
          rw [h1]; exact LoewnerLE.refl _
        have hub := norm_trace_le_rootFidelity_of_loewner (hP.smul_real ha) (hQ.smul_real hb) hR' hS'
        have htr' : (Matrix.trace (R'ᴴ * S')).re =
            Real.sqrt (a * b) * (Matrix.trace (Rᴴ * S)).re := by
          change (Matrix.trace (((ca : ℂ) • R)ᴴ * ((cb : ℂ) • S))).re = _
          rw [hconj_real ca R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
            smul_eq_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul ha, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [← htr, ← htr']
        exact le_trans (Complex.re_le_norm _) hub

/-- Exact Data Processing Inequality for quantum root fidelity under any finite-Kraus `CPTPMap`:
    `rootFidelity P Q ≤ rootFidelity (Φ.apply P) (Φ.apply Q)`. -/
theorem CPTPMap.rootFidelity_le_apply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : IsPSD P) (hQ : IsPSD Q) :
    rootFidelity P Q ≤ rootFidelity (Φ.apply P) (Φ.apply Q) := by
  rcases exists_contraction_factors_rootFidelity hP hQ with ⟨R, S, hR, hS, htr⟩
  let R' : Matrix (Fin d₂) (Fin (Φ.r * d₁)) ℂ :=
    Matrix.of fun i p =>
      (Φ.K (finProdFinEquiv.symm p).1 * R) i (finProdFinEquiv.symm p).2
  let S' : Matrix (Fin d₂) (Fin (Φ.r * d₁)) ℂ :=
    Matrix.of fun i p =>
      (Φ.K (finProdFinEquiv.symm p).1 * S) i (finProdFinEquiv.symm p).2
  have hmul : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      (Matrix.of fun i (p : Fin (Φ.r * d₁)) =>
        (Φ.K (finProdFinEquiv.symm p).1 * X) i (finProdFinEquiv.symm p).2) *
      (Matrix.of fun i (p : Fin (Φ.r * d₁)) =>
        (Φ.K (finProdFinEquiv.symm p).1 * X) i (finProdFinEquiv.symm p).2)ᴴ =
      Φ.apply (X * Xᴴ) := by
    intro X
    ext i j
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      CPTPMap.apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (∑ y : Fin d₁, (Φ.K k * X) i y * star ((Φ.K k * X) j y)) =
        ((Φ.K k * X) * (Φ.K k * X)ᴴ) i j := rfl
    rw [h1, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hR' : R' * R'ᴴ ≼ₗ Φ.apply P := by
    dsimp [R']
    rw [hmul R]
    exact Φ.map_loewner hR
  have hS' : S' * S'ᴴ ≼ₗ Φ.apply Q := by
    dsimp [S']
    rw [hmul S, hS]
    exact LoewnerLE.refl _
  have htr' : Matrix.trace (R'ᴴ * S') = Matrix.trace (Rᴴ * S) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, R', S',
      Matrix.of_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    change (∑ k : Fin Φ.r, Matrix.trace ((Φ.K k * R)ᴴ * (Φ.K k * S))) = Matrix.trace (Rᴴ * S)
    have hterm : ∀ k : Fin Φ.r,
        Matrix.trace ((Φ.K k * R)ᴴ * (Φ.K k * S)) =
          Matrix.trace (Rᴴ * ((Φ.K k)ᴴ * Φ.K k) * S) := by
      intro k
      rw [conjTranspose_mul]
      simp [Matrix.mul_assoc]
    simp_rw [hterm, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, Φ.trace_preserving,
      Matrix.mul_one]
  have hub := norm_trace_le_rootFidelity_of_loewner (Φ.map_psd hP) (Φ.map_psd hQ) hR' hS'
  rw [htr'] at hub
  rw [← htr]
  exact le_trans (Complex.re_le_norm _) hub

end ZeroInterDuality
