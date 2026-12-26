module

public import ExpErrorSpectralKernel.DualPostProcessing
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Complex.Basic

/-!
# Spectral-Kernel Operator Sandwich, Rank-At-Most-Two Hermitian Duality Witness, and Signed Reconstruction

This module formalizes the operator-algebraic duality between spectral-kernel geometric operator norms,
rank-at-most-two Hermitian trace witnesses, and complex-coefficient signed resolutions of the
identity:

1. **Positive-Definite Square Roots, Euclidean Sphere Compactness, and `ℓ₂`-Operator Norms**:
   - Positive-definite matrix square roots `matSqrtPD` (`M^{1/2}`) and inverse square roots
     `matInvSqrtPD` (`M^{-1/2}`) with exact invertibility `M^{1/2} M^{-1/2} = M^{-1/2} M^{1/2} = I`;
   - Sesquilinear inner product `vecInner`, Euclidean norm `vecNorm`, self-contained Cauchy–Schwarz
     inequality `norm_vecInner_le`, compactness of the complex unit sphere `unitSphere d`, and
     induced matrix `ℓ₂`-operator norm `matOpNorm`.
2. **Spectral-Kernel Geometric Operator Norm & Sandwich Constants**:
   - Spectral-kernel geometric operator norm `operatorPencilRadius hM hN = sup_{‖x‖=‖y‖=1} ‖⟨M^{1/2} x, N^{1/2} y⟩‖`
     and exact equivalence `operatorPencilRadius hM hN = matOpNorm (M^{1/2} N^{1/2})`;
   - Spectral-kernel sandwich constants `sandwichKappa hU hV J = ‖A_V^{-1/2} J A_U^{1/2}‖_{op}^2`.
3. **Rank-At-Most-Two Hermitian Witness Theorem**:
   - Proves attainment on the compact unit sphere of unit vectors `x, y ∈ ℂ^{d_U}` with
     `⟨u, v⟩ = R_U(M, N)` (`u = M_U^{1/2} x`, `v = N_U^{1/2} y`);
   - Defines `T = (1 / 2) (u vᴴ + v uᴴ)` and proves `T.IsHermitian`, `range(T) ⊆ span{u, v}`,
     `T.rank ≤ 2`, `Tr T = R_U(M, N)`, and the universal sandwich inequality
     `‖Tr(T Jᴴ J)‖ ≤ √(κ_a(J) κ_b(J)) R_V(M, N)` for every target dimension `d_V`, every positive-
     definite pair `(M_V, N_V)`, and every matrix `J : ℂ^{d_U} → ℂ^{d_V}`.
4. **Complex-Coefficient Signed Reconstruction Transfer Theorem**:
   - Proves that a Hermitian witness `T` satisfying `Tr T = r_U^h` and
     `‖Tr(T J_jᴴ J_j)‖ ≤ κ(J_j) r_{V_j}^h` transfers across **any complex-coefficient** signed
     resolution of the identity `∑_j t_j J_jᴴ J_j = I_U` (`t_j ∈ ℂ`) to yield
     `r_U^h ≤ ∑_j ‖t_j‖ κ(J_j) r_{V_j}^h`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExpErrorSpectralKernel

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Positive-Definite Matrix Square Roots and Inverse Square Roots -/

/-- Strictly positive definite Hermitian square root `A^{1/2}` of a positive-definite matrix `A`. -/
def matSqrtPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 Real.sqrt

/-- Strictly positive definite Hermitian inverse square root `A^{-1/2}` of a PD matrix `A`. -/
def matInvSqrtPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 (fun x => (Real.sqrt x)⁻¹)

lemma matSqrtPD_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    (matSqrtPD hA).IsHermitian :=
  hermFuncCalc_isHermitian hA.1 Real.sqrt

lemma matInvSqrtPD_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    (matInvSqrtPD hA).IsHermitian :=
  hermFuncCalc_isHermitian hA.1 _

lemma matSqrtPD_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    IsPD (matSqrtPD hA) :=
  hermFuncCalc_isPD hA.1 fun i => Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i)

lemma matInvSqrtPD_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    IsPD (matInvSqrtPD hA) :=
  hermFuncCalc_isPD hA.1 fun i => inv_pos.mpr (Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i))

lemma matSqrtPD_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matSqrtPD hA * matSqrtPD hA = A :=
  matSqrt_mul_self hA.isPSD

lemma matSqrtPD_mul_invSqrtPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matSqrtPD hA * matInvSqrtPD hA = 1 := by
  unfold matSqrtPD matInvSqrtPD
  rw [hermFuncCalc_mul]
  have hc : hermFuncCalc hA.1 (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) =
      hermFuncCalc hA.1 (fun _ => 1) := by
    refine hermFuncCalc_congr hA.1 fun i => ?_
    have hne : Real.sqrt (hA.1.eigenvalues i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i))
    exact mul_inv_cancel₀ hne
  rw [hc, hermFuncCalc_const_one]

lemma matInvSqrtPD_mul_sqrtPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPD A) :
    matInvSqrtPD hA * matSqrtPD hA = 1 := by
  unfold matSqrtPD matInvSqrtPD
  rw [hermFuncCalc_mul]
  have hc : hermFuncCalc hA.1 (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) =
      hermFuncCalc hA.1 (fun _ => 1) := by
    refine hermFuncCalc_congr hA.1 fun i => ?_
    have hne : Real.sqrt (hA.1.eigenvalues i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hA i))
    exact inv_mul_cancel₀ hne
  rw [hc, hermFuncCalc_const_one]

/-! ## 2. Complex Euclidean Inner Product, Unit Sphere Compactness, and `ℓ₂`-Operator Norm -/

/-- Standard sesquilinear inner product `⟨u, v⟩ = ∑ i, conj(u i) * v i` on `ℂ^d`. -/
def vecInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (u i) * v i

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, |x i|²` on `ℂ^d`. -/
def vecNormSq {d : ℕ} (x : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, Complex.normSq (x i)

/-- Euclidean `ℓ₂` norm `‖x‖₂ = √(∑ i, |x i|²)` on `ℂ^d`. -/
def vecNorm {d : ℕ} (x : Fin d → ℂ) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- Unit `ℓ₂`-sphere predicate `‖x‖₂² = 1` on `ℂ^d`. -/
def IsUnitVec {d : ℕ} (x : Fin d → ℂ) : Prop :=
  vecNormSq x = 1

/-- The complex Euclidean unit sphere `{x ∈ ℂ^d | ‖x‖₂² = 1}`. -/
def unitSphere (d : ℕ) : Set (Fin d → ℂ) :=
  {x : Fin d → ℂ | IsUnitVec x}

lemma vecNormSq_nonneg {d : ℕ} (x : Fin d → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

lemma vecNorm_nonneg {d : ℕ} (x : Fin d → ℂ) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

@[simp]
lemma vecNormSq_zero (d : ℕ) : vecNormSq (0 : Fin d → ℂ) = 0 := by
  simp [vecNormSq]

@[simp]
lemma vecNorm_zero (d : ℕ) : vecNorm (0 : Fin d → ℂ) = 0 := by
  simp [vecNorm]

lemma vecNormSq_eq_zero_iff {d : ℕ} {x : Fin d → ℂ} :
    vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)).mp h
    ext i
    exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
  · rintro rfl; exact vecNormSq_zero d

lemma vecNorm_eq_zero_iff {d : ℕ} {x : Fin d → ℂ} :
    vecNorm x = 0 ↔ x = 0 := by
  unfold vecNorm
  rw [Real.sqrt_eq_zero (vecNormSq_nonneg x), vecNormSq_eq_zero_iff]

lemma vecNorm_pos_iff {d : ℕ} {x : Fin d → ℂ} :
    0 < vecNorm x ↔ x ≠ 0 := by
  constructor
  · intro h hx; subst hx; simp at h
  · intro hx
    exact lt_of_le_of_ne (vecNorm_nonneg x) (Ne.symm (vecNorm_eq_zero_iff.not.mpr hx))

lemma vecNorm_sq {d : ℕ} (x : Fin d → ℂ) :
    (vecNorm x) ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

lemma vecNormSq_smul {d : ℕ} (c : ℂ) (x : Fin d → ℂ) :
    vecNormSq (c • x) = Complex.normSq c * vecNormSq x := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, map_mul]

lemma vecNorm_smul {d : ℕ} (c : ℂ) (x : Fin d → ℂ) :
    vecNorm (c • x) = ‖c‖ * vecNorm x := by
  unfold vecNorm
  rw [vecNormSq_smul, Real.sqrt_mul (Complex.normSq_nonneg c),
      Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg c)]

lemma isUnitVec_iff_vecNorm_eq_one {d : ℕ} {x : Fin d → ℂ} :
    IsUnitVec x ↔ vecNorm x = 1 := by
  unfold IsUnitVec vecNorm
  constructor
  · intro h; rw [h, Real.sqrt_one]
  · intro h
    have hsq : (Real.sqrt (vecNormSq x)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (vecNormSq_nonneg x), one_pow] at hsq
    exact hsq

lemma vecInner_self_eq_vecNormSq {d : ℕ} (x : Fin d → ℂ) :
    vecInner x x = (vecNormSq x : ℂ) := by
  unfold vecInner vecNormSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj]

lemma star_vecInner {d : ℕ} (u v : Fin d → ℂ) :
    star (vecInner u v) = vecInner v u := by
  unfold vecInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', star_star, mul_comm]

lemma vecInner_smul_left {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  unfold vecInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma vecInner_smul_right {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  unfold vecInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma vecInner_sub_left {d : ℕ} (u₁ u₂ v : Fin d → ℂ) :
    vecInner (u₁ - u₂) v = vecInner u₁ v - vecInner u₂ v := by
  unfold vecInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, star_sub]
  ring

lemma vecInner_sub_right {d : ℕ} (u v₁ v₂ : Fin d → ℂ) :
    vecInner u (v₁ - v₂) = vecInner u v₁ - vecInner u v₂ := by
  unfold vecInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

lemma vecInner_zero_left {d : ℕ} (v : Fin d → ℂ) :
    vecInner (0 : Fin d → ℂ) v = 0 := by
  simp [vecInner]

lemma vecInner_zero_right {d : ℕ} (u : Fin d → ℂ) :
    vecInner u (0 : Fin d → ℂ) = 0 := by
  simp [vecInner]

lemma vecInner_mulVec_left {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ)
    (u : Fin r → ℂ) (v : Fin c → ℂ) :
    vecInner (Aᴴ *ᵥ u) v = vecInner u (A *ᵥ v) := by
  unfold vecInner
  simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Cauchy–Schwarz inequality `‖⟨u, v⟩‖ ≤ ‖u‖₂ ‖v‖₂` on `ℂ^d`. -/
theorem norm_vecInner_le {d : ℕ} (u v : Fin d → ℂ) :
    ‖vecInner u v‖ ≤ vecNorm u * vecNorm v := by
  by_cases hv : v = 0
  · subst hv
    simp [vecInner_zero_right]
  · have hB_pos : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (vecNormSq_eq_zero_iff.not.mpr hv))
    let A := vecNormSq u
    let B := vecNormSq v
    let Bc : ℂ := (B : ℂ)
    let z := vecInner u v
    let w : Fin d → ℂ := Bc • u - star z • v
    have hw_eq : (vecNormSq w : ℂ) = (B : ℂ) * ((A : ℂ) * (B : ℂ) - (‖z‖ ^ 2 : ℝ)) := by
      rw [← vecInner_self_eq_vecNormSq w]
      change vecInner (Bc • u - star z • v) (Bc • u - star z • v) = _
      rw [vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
          vecInner_smul_left, vecInner_smul_right, vecInner_smul_left,
          vecInner_smul_left, vecInner_smul_right, vecInner_smul_left,
          vecInner_smul_right, vecInner_smul_right,
          star_star, vecInner_self_eq_vecNormSq u, vecInner_self_eq_vecNormSq v]
      have hconjB : star Bc = (B : ℂ) := by dsimp [Bc]; simp
      have hBc : Bc = (B : ℂ) := rfl
      have hvu : vecInner v u = star z := (star_vecInner u v).symm
      have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, hzz]
      rw [hconjB, hBc, hvu]
      calc
        ((B : ℂ) * ((B : ℂ) * (A : ℂ)) - (B : ℂ) * (star z * z)) -
            (z * ((B : ℂ) * star z) - z * (star z * (B : ℂ)))
          = (B : ℂ) * ((A : ℂ) * (B : ℂ)) - (B : ℂ) * (star z * z) := by ring
        _ = (B : ℂ) * ((A : ℂ) * (B : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
            rw [hsz]; push_cast; ring
    have hw_re := congrArg Complex.re hw_eq
    simp only [Complex.ofReal_re] at hw_re
    have hw_real : vecNormSq w = B * (A * B - ‖z‖ ^ 2) := by
      have hcast : ((B * (A * B - ‖z‖ ^ 2) : ℝ) : ℂ) =
          (B : ℂ) * ((A : ℂ) * (B : ℂ) - (‖z‖ ^ 2 : ℝ)) := by push_cast; ring
      rw [← hcast, Complex.ofReal_re] at hw_re
      exact hw_re
    have hw_nn : 0 ≤ vecNormSq w := vecNormSq_nonneg w
    rw [hw_real] at hw_nn
    have hdiff_nn : 0 ≤ A * B - ‖z‖ ^ 2 := by nlinarith
    have hsq_le : ‖z‖ ^ 2 ≤ A * B := by linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul (vecNormSq_nonneg u)] at hsqrt
    exact hsqrt

lemma continuous_sum_fin {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {n : ℕ} {f : Fin n → α → β}
    (hf : ∀ i : Fin n, Continuous (f i)) :
    Continuous (fun a => ∑ i : Fin n, f i a) := by
  have hind : ∀ s : Finset (Fin n), Continuous (fun a => ∑ i ∈ s, f i a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      have heq : (fun a => ∑ j ∈ insert i s, f j a) =
          fun a => f i a + ∑ j ∈ s, f j a := by
        ext a; exact Finset.sum_insert hi
      rw [heq]
      exact (hf i).add ih
  exact hind Finset.univ

lemma continuous_vecNormSq (d : ℕ) : Continuous (vecNormSq (d := d)) :=
  continuous_sum_fin fun i =>
    Complex.continuous_normSq.comp (continuous_apply i)

lemma continuous_vecNorm (d : ℕ) : Continuous (vecNorm (d := d)) :=
  Real.continuous_sqrt.comp (continuous_vecNormSq d)

lemma continuous_vecInner (d : ℕ) :
    Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) => vecInner p.1 p.2) :=
  continuous_sum_fin fun i =>
    (continuous_star.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)

lemma isCompact_unitSphere (d : ℕ) : IsCompact (unitSphere d) := by
  have hclosed : IsClosed (unitSphere d) :=
    isClosed_eq (continuous_vecNormSq d) continuous_const
  have hsub : unitSphere d ⊆ Metric.closedBall (0 : Fin d → ℂ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hle : Complex.normSq (x i) ≤ vecNormSq x :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
    rw [hx, Complex.normSq_eq_norm_sq] at hle
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg (x i)), Real.sqrt_one] at hs
  exact (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset hclosed hsub

lemma unitSphere_nonempty {d : ℕ} (hd : 0 < d) : (unitSphere d).Nonempty := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single i₀ 1, ?_⟩
  change ∑ j : Fin d, Complex.normSq ((Pi.single i₀ (1 : ℂ) : Fin d → ℂ) j) = 1
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i₀))

/-- Induced `ℓ₂ → ℓ₂` operator norm `‖A‖_{op} = sup_{‖x‖₂ = 1} ‖A x‖₂` of a rectangular matrix. -/
def matOpNorm {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin c → ℂ, IsUnitVec x ∧ t = vecNorm (A *ᵥ x)}

lemma continuous_mulVec_mat {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ) :
    Continuous (fun x : Fin c → ℂ => A *ᵥ x) :=
  continuous_pi fun _ =>
    continuous_sum_fin fun j =>
      continuous_const.mul (continuous_apply j)

lemma bddAbove_matOpNorm_set {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ) :
    BddAbove {t : ℝ | ∃ x : Fin c → ℂ, IsUnitVec x ∧ t = vecNorm (A *ᵥ x)} := by
  have himg : {t : ℝ | ∃ x : Fin c → ℂ, IsUnitVec x ∧ t = vecNorm (A *ᵥ x)} =
      (fun x : Fin c → ℂ => vecNorm (A *ᵥ x)) '' unitSphere c := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [himg]
  exact ((isCompact_unitSphere c).image ((continuous_vecNorm r).comp (continuous_mulVec_mat A))).bddAbove

lemma matOpNorm_nonneg {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ) :
    0 ≤ matOpNorm A := by
  by_cases hc : 0 < c
  · obtain ⟨x₀, hx₀⟩ := unitSphere_nonempty hc
    exact le_trans (vecNorm_nonneg (A *ᵥ x₀))
      (le_csSup (bddAbove_matOpNorm_set A) ⟨x₀, hx₀, rfl⟩)
  · have hc0 : c = 0 := Nat.eq_zero_of_not_pos hc
    subst hc0
    have hemp : {t : ℝ | ∃ x : Fin 0 → ℂ, IsUnitVec x ∧ t = vecNorm (A *ᵥ x)} = ∅ := by
      ext t
      constructor
      · rintro ⟨x, hx, _⟩
        have h0 : vecNormSq x = 0 := by simp [vecNormSq]
        rw [hx] at h0
        norm_num at h0
      · intro h; exact False.elim h
    unfold matOpNorm
    rw [hemp, Real.sSup_empty]

/-- Fundamental `ℓ₂`-operator norm inequality `‖A x‖₂ ≤ ‖A‖_{op} ‖x‖₂` for all `x ∈ ℂ^c`. -/
theorem vecNorm_mulVec_le_matOpNorm {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℂ)
    (x : Fin c → ℂ) :
    vecNorm (A *ᵥ x) ≤ matOpNorm A * vecNorm x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx_pos : 0 < vecNorm x := vecNorm_pos_iff.mpr hx
    let α : ℂ := (1 : ℂ) / (vecNorm x : ℂ)
    have hα_norm : ‖α‖ = (vecNorm x)⁻¹ := by
      dsimp [α]
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx_pos, one_div]
    let x_hat : Fin c → ℂ := α • x
    have hx_hat_unit : IsUnitVec x_hat := by
      rw [isUnitVec_iff_vecNorm_eq_one]
      change vecNorm (α • x) = 1
      rw [vecNorm_smul, hα_norm, inv_mul_cancel₀ (ne_of_gt hnx_pos)]
    have hle_sup : vecNorm (A *ᵥ x_hat) ≤ matOpNorm A :=
      le_csSup (bddAbove_matOpNorm_set A) ⟨x_hat, hx_hat_unit, rfl⟩
    have hscale : vecNorm (A *ᵥ x_hat) = (vecNorm x)⁻¹ * vecNorm (A *ᵥ x) := by
      change vecNorm (A *ᵥ (α • x)) = _
      rw [mulVec_smul, vecNorm_smul, hα_norm]
    rw [hscale] at hle_sup
    have hmul := mul_le_mul_of_nonneg_right hle_sup (le_of_lt hnx_pos)
    have hlhs : (vecNorm x)⁻¹ * vecNorm (A *ᵥ x) * vecNorm x = vecNorm (A *ᵥ x) := by
      have hne : vecNorm x ≠ 0 := ne_of_gt hnx_pos
      field_simp [hne]
    rwa [hlhs] at hmul

/-! ## 3. Spectral-Kernel Geometric Operator Norm and Sandwich Constants -/

/-- Spectral-kernel geometric operator norm
    `R_U(M, N) = sup_{‖x‖₂ = ‖y‖₂ = 1} ‖⟨M^{1/2} x, N^{1/2} y⟩‖`. -/
def operatorPencilRadius {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsPD M) (hN : IsPD N) : ℝ :=
  sSup {t : ℝ | ∃ x y : Fin d → ℂ,
    IsUnitVec x ∧ IsUnitVec y ∧ t = ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖}

/-- Spectral-kernel operator sandwich constant `κ(J) = ‖A_V^{-1/2} J A_U^{1/2}‖_{op}^2`. -/
def sandwichKappa {d_U d_V : ℕ}
    {A_U : Matrix (Fin d_U) (Fin d_U) ℂ} {A_V : Matrix (Fin d_V) (Fin d_V) ℂ}
    (hU : IsPD A_U) (hV : IsPD A_V) (J : Matrix (Fin d_V) (Fin d_U) ℂ) : ℝ :=
  (matOpNorm (matInvSqrtPD hV * J * matSqrtPD hU)) ^ 2

lemma sandwichKappa_nonneg {d_U d_V : ℕ}
    {A_U : Matrix (Fin d_U) (Fin d_U) ℂ} {A_V : Matrix (Fin d_V) (Fin d_V) ℂ}
    (hU : IsPD A_U) (hV : IsPD A_V) (J : Matrix (Fin d_V) (Fin d_U) ℂ) :
    0 ≤ sandwichKappa hU hV J :=
  sq_nonneg _

lemma sqrt_sandwichKappa {d_U d_V : ℕ}
    {A_U : Matrix (Fin d_U) (Fin d_U) ℂ} {A_V : Matrix (Fin d_V) (Fin d_V) ℂ}
    (hU : IsPD A_U) (hV : IsPD A_V) (J : Matrix (Fin d_V) (Fin d_U) ℂ) :
    Real.sqrt (sandwichKappa hU hV J) = matOpNorm (matInvSqrtPD hV * J * matSqrtPD hU) :=
  Real.sqrt_sq (matOpNorm_nonneg _)

lemma bddAbove_operatorPencilRadius_set {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsPD M) (hN : IsPD N) :
    BddAbove {t : ℝ | ∃ x y : Fin d → ℂ,
      IsUnitVec x ∧ IsUnitVec y ∧ t = ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖} := by
  refine ⟨matOpNorm (matSqrtPD hM) * matOpNorm (matSqrtPD hN), ?_⟩
  rintro t ⟨x, y, hx, hy, rfl⟩
  have hnx : vecNorm x = 1 := isUnitVec_iff_vecNorm_eq_one.mp hx
  have hny : vecNorm y = 1 := isUnitVec_iff_vecNorm_eq_one.mp hy
  calc
    ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖
      ≤ vecNorm (matSqrtPD hM *ᵥ x) * vecNorm (matSqrtPD hN *ᵥ y) := norm_vecInner_le _ _
    _ ≤ (matOpNorm (matSqrtPD hM) * vecNorm x) * (matOpNorm (matSqrtPD hN) * vecNorm y) :=
        mul_le_mul (vecNorm_mulVec_le_matOpNorm _ x) (vecNorm_mulVec_le_matOpNorm _ y)
          (vecNorm_nonneg _) (mul_nonneg (matOpNorm_nonneg _) (vecNorm_nonneg _))
    _ = matOpNorm (matSqrtPD hM) * matOpNorm (matSqrtPD hN) := by rw [hnx, hny]; ring

lemma operatorPencilRadius_nonneg {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsPD M) (hN : IsPD N) :
    0 ≤ operatorPencilRadius hM hN := by
  by_cases hd : 0 < d
  · obtain ⟨x₀, hx₀⟩ := unitSphere_nonempty hd
    exact le_trans (norm_nonneg _)
      (le_csSup (bddAbove_operatorPencilRadius_set hM hN) ⟨x₀, x₀, hx₀, hx₀, rfl⟩)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hemp : {t : ℝ | ∃ x y : Fin 0 → ℂ,
        IsUnitVec x ∧ IsUnitVec y ∧
          t = ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖} = ∅ := by
      ext t
      constructor
      · rintro ⟨x, _, hx, _, _⟩
        have h0 : vecNormSq x = 0 := by simp [vecNormSq]
        rw [hx] at h0; norm_num at h0
      · intro h; exact False.elim h
    unfold operatorPencilRadius
    rw [hemp, Real.sSup_empty]

/-- Exact equivalence between the bilinear supremum `operatorPencilRadius hM hN` and the operator norm
    `‖M^{1/2} N^{1/2}‖_{op}`! -/
theorem operatorPencilRadius_eq_matOpNorm {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsPD M) (hN : IsPD N) :
    operatorPencilRadius hM hN = matOpNorm (matSqrtPD hM * matSqrtPD hN) := by
  by_cases hd : 0 < d
  · obtain ⟨e₀, he₀⟩ := unitSphere_nonempty hd
    have hMH : (matSqrtPD hM)ᴴ = matSqrtPD hM := (matSqrtPD_isHermitian hM).eq
    have hinner_eq : ∀ x y : Fin d → ℂ,
        vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y) =
          vecInner x ((matSqrtPD hM * matSqrtPD hN) *ᵥ y) := by
      intro x y
      conv_lhs => rw [← hMH]
      rw [vecInner_mulVec_left, mulVec_mulVec]
    apply le_antisymm
    · refine csSup_le ⟨_, e₀, e₀, he₀, he₀, rfl⟩ ?_
      rintro t ⟨x, y, hx, hy, rfl⟩
      rw [hinner_eq]
      have hnx : vecNorm x = 1 := isUnitVec_iff_vecNorm_eq_one.mp hx
      calc
        ‖vecInner x ((matSqrtPD hM * matSqrtPD hN) *ᵥ y)‖
          ≤ vecNorm x * vecNorm ((matSqrtPD hM * matSqrtPD hN) *ᵥ y) := norm_vecInner_le _ _
        _ = vecNorm ((matSqrtPD hM * matSqrtPD hN) *ᵥ y) := by rw [hnx, one_mul]
        _ ≤ matOpNorm (matSqrtPD hM * matSqrtPD hN) :=
            le_csSup (bddAbove_matOpNorm_set _) ⟨y, hy, rfl⟩
    · refine csSup_le ⟨_, e₀, he₀, rfl⟩ ?_
      rintro t ⟨y, hy, rfl⟩
      let w := (matSqrtPD hM * matSqrtPD hN) *ᵥ y
      by_cases hw : w = 0
      · change vecNorm w ≤ operatorPencilRadius hM hN
        rw [hw, vecNorm_zero]
        exact operatorPencilRadius_nonneg hM hN
      · have hnw_pos : 0 < vecNorm w := vecNorm_pos_iff.mpr hw
        let α : ℂ := (1 : ℂ) / (vecNorm w : ℂ)
        have hα_norm : ‖α‖ = (vecNorm w)⁻¹ := by
          dsimp [α]
          rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnw_pos, one_div]
        let x : Fin d → ℂ := α • w
        have hx_unit : IsUnitVec x := by
          rw [isUnitVec_iff_vecNorm_eq_one]
          change vecNorm (α • w) = 1
          rw [vecNorm_smul, hα_norm, inv_mul_cancel₀ (ne_of_gt hnw_pos)]
        have heq_norm : ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖ = vecNorm w := by
          rw [hinner_eq]
          change ‖vecInner (α • w) w‖ = vecNorm w
          rw [vecInner_smul_left, vecInner_self_eq_vecNormSq, norm_mul, norm_star,
              hα_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vecNormSq_nonneg w)]
          rw [← vecNorm_sq w]
          have hne : vecNorm w ≠ 0 := ne_of_gt hnw_pos
          field_simp [hne]
        rw [← heq_norm]
        exact le_csSup (bddAbove_operatorPencilRadius_set hM hN) ⟨x, y, hx_unit, hy, rfl⟩
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    apply le_antisymm
    · have hemp : {t : ℝ | ∃ x y : Fin 0 → ℂ,
          IsUnitVec x ∧ IsUnitVec y ∧
            t = ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖} = ∅ := by
        ext t
        constructor
        · rintro ⟨x, _, hx, _, _⟩
          have h0 : vecNormSq x = 0 := by simp [vecNormSq]
          rw [hx] at h0; norm_num at h0
        · intro h; exact False.elim h
      unfold operatorPencilRadius; rw [hemp, Real.sSup_empty]
      exact matOpNorm_nonneg _
    · have hemp : {t : ℝ | ∃ x : Fin 0 → ℂ,
          IsUnitVec x ∧ t = vecNorm ((matSqrtPD hM * matSqrtPD hN) *ᵥ x)} = ∅ := by
        ext t
        constructor
        · rintro ⟨x, hx, _⟩
          have h0 : vecNormSq x = 0 := by simp [vecNormSq]
          rw [hx] at h0; norm_num at h0
        · intro h; exact False.elim h
      unfold matOpNorm; rw [hemp, Real.sSup_empty]
      exact operatorPencilRadius_nonneg hM hN

/-- Homogeneous bilinear spectral-kernel bound for arbitrary (not necessarily unit) vectors `x, y ∈ ℂ^d`:
    `‖⟨M^{1/2} x, N^{1/2} y⟩‖ ≤ R(M, N) ‖x‖₂ ‖y‖₂`. -/
lemma norm_vecInner_sqrtPD_le {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsPD M) (hN : IsPD N) (x y : Fin d → ℂ) :
    ‖vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y)‖ ≤
      operatorPencilRadius hM hN * vecNorm x * vecNorm y := by
  have hMH : (matSqrtPD hM)ᴴ = matSqrtPD hM := (matSqrtPD_isHermitian hM).eq
  have hinner_eq : vecInner (matSqrtPD hM *ᵥ x) (matSqrtPD hN *ᵥ y) =
      vecInner x ((matSqrtPD hM * matSqrtPD hN) *ᵥ y) := by
    conv_lhs => rw [← hMH]
    rw [vecInner_mulVec_left, mulVec_mulVec]
  rw [hinner_eq, operatorPencilRadius_eq_matOpNorm]
  calc
    ‖vecInner x ((matSqrtPD hM * matSqrtPD hN) *ᵥ y)‖
      ≤ vecNorm x * vecNorm ((matSqrtPD hM * matSqrtPD hN) *ᵥ y) := norm_vecInner_le _ _
    _ ≤ vecNorm x * (matOpNorm (matSqrtPD hM * matSqrtPD hN) * vecNorm y) :=
        mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_matOpNorm _ y) (vecNorm_nonneg x)
    _ = matOpNorm (matSqrtPD hM * matSqrtPD hN) * vecNorm x * vecNorm y := by ring

/-! ## 4. Outer-Product Rank-At-Most-Two Hermitian Witness Theorem -/

/-- Rank-one outer product matrix `a bᴴ` with entries `(a bᴴ)_{i j} = a_i * conj(b_j)`. -/
def outerProd {d : ℕ} (a b : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => a i * star (b j)

/-- Symmetrized rank-at-most-two Hermitian witness `T = (1 / 2) (u vᴴ + v uᴴ)`. -/
def symOuterWitness {d : ℕ} (u v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 : ℂ) / 2) • (outerProd u v + outerProd v u)

lemma outerProd_conjTranspose {d : ℕ} (a b : Fin d → ℂ) :
    (outerProd a b)ᴴ = outerProd b a := by
  ext i j
  simp [outerProd, conjTranspose_apply, mul_comm]

lemma outerProd_mulVec {d : ℕ} (a b w : Fin d → ℂ) :
    outerProd a b *ᵥ w = (vecInner b w) • a := by
  ext i
  simp only [outerProd, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    vecInner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma trace_outerProd {d : ℕ} (a b : Fin d → ℂ) :
    Matrix.trace (outerProd a b) = vecInner b a := by
  simp only [Matrix.trace, Matrix.diag, outerProd, Matrix.of_apply, vecInner]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma trace_outerProd_conjTranspose_mul {d_U d_V : ℕ}
    (a b : Fin d_U → ℂ) (J : Matrix (Fin d_V) (Fin d_U) ℂ) :
    Matrix.trace (outerProd a b * (Jᴴ * J)) = vecInner (J *ᵥ b) (J *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProd, Matrix.of_apply,
    conjTranspose_apply, vecInner, mulVec, dotProduct]
  calc
    (∑ i : Fin d_U, ∑ k : Fin d_U, a i * star (b k) * ∑ l : Fin d_V, star (J l k) * J l i)
      = ∑ i : Fin d_U, ∑ k : Fin d_U, ∑ l : Fin d_V,
          (star (J l k) * star (b k)) * (J l i * a i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : Fin d_V,
          (∑ k : Fin d_U, star (J l k) * star (b k)) * (∑ i : Fin d_U, J l i * a i) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2
          ext k
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ l : Fin d_V,
          star (∑ k : Fin d_U, J l k * b k) * (∑ i : Fin d_U, J l i * a i) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [star_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [star_mul, mul_comm]

lemma symOuterWitness_isHermitian {d : ℕ} (u v : Fin d → ℂ) :
    (symOuterWitness u v).IsHermitian := by
  unfold symOuterWitness
  have hstar : star ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by simp
  rw [IsHermitian, conjTranspose_smul, hstar,
      conjTranspose_add, outerProd_conjTranspose, outerProd_conjTranspose, add_comm]

lemma symOuterWitness_range_le_span {d : ℕ} (u v : Fin d → ℂ) :
    LinearMap.range (symOuterWitness u v).mulVecLin ≤
      Submodule.span ℂ ({u, v} : Set (Fin d → ℂ)) := by
  rintro _ ⟨w, rfl⟩
  change symOuterWitness u v *ᵥ w ∈ Submodule.span ℂ ({u, v} : Set (Fin d → ℂ))
  unfold symOuterWitness
  rw [smul_mulVec, add_mulVec, outerProd_mulVec, outerProd_mulVec, smul_add,
      smul_smul, smul_smul]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {v})))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))

lemma symOuterWitness_rank_le_two {d : ℕ} (u v : Fin d → ℂ) :
    (symOuterWitness u v).rank ≤ 2 := by
  classical
  change Module.finrank ℂ ↥(LinearMap.range (symOuterWitness u v).mulVecLin) ≤ 2
  have hle1 : Module.finrank ℂ ↥(LinearMap.range (symOuterWitness u v).mulVecLin) ≤
      Module.finrank ℂ ↥(Submodule.span ℂ ({u, v} : Set (Fin d → ℂ))) :=
    Submodule.finrank_mono (symOuterWitness_range_le_span u v)
  have hle2 : Module.finrank ℂ ↥(Submodule.span ℂ ({u, v} : Set (Fin d → ℂ))) ≤
      ({u, v} : Set (Fin d → ℂ)).toFinset.card :=
    finrank_span_le_card ({u, v} : Set (Fin d → ℂ))
  have hle3 : ({u, v} : Set (Fin d → ℂ)).toFinset.card ≤ 2 := by
    have hfs : ({u, v} : Set (Fin d → ℂ)).toFinset = ({u, v} : Finset (Fin d → ℂ)) := by simp
    rw [hfs]
    exact Finset.card_le_two
  exact le_trans hle1 (le_trans hle2 hle3)

/-- **Theorem A (Explicit Rank-At-Most-Two Hermitian Dual Witness Theorem)**:
    For any `d_U ≥ 1` and any positive-definite pair `(M_U, N_U)` on `ℂ^{d_U}`, there exist unit
    vectors `x, y ∈ ℂ^{d_U}` such that with `u = M_U^{1/2} x`, `v = N_U^{1/2} y`, and
    `T = (1 / 2) (u vᴴ + v uᴴ)`:
    1. `⟨u, v⟩ = R_U(M_U, N_U)`;
    2. `T` is Hermitian, `range(T) ⊆ span{u, v}`, and `T.rank ≤ 2`;
    3. `Tr T = R_U(M_U, N_U)`;
    4. For **every** target dimension `d_V`, **every** positive-definite pair `(M_V, N_V)` on
       `ℂ^{d_V}`, and **every** linear map `J : ℂ^{d_U} → ℂ^{d_V}`,
       `‖Tr(T Jᴴ J)‖ ≤ √(κ_a(J) κ_b(J)) R_V(M_V, N_V)`. -/
theorem exists_rank_le_two_hermitian_dual_witness {d_U : ℕ} (hdU : 0 < d_U)
    {M_U N_U : Matrix (Fin d_U) (Fin d_U) ℂ} (hMU : IsPD M_U) (hNU : IsPD N_U) :
    ∃ x y : Fin d_U → ℂ,
      IsUnitVec x ∧ IsUnitVec y ∧
      let u := matSqrtPD hMU *ᵥ x
      let v := matSqrtPD hNU *ᵥ y
      let T := symOuterWitness u v
      vecInner u v = (operatorPencilRadius hMU hNU : ℂ) ∧
      T.IsHermitian ∧
      LinearMap.range T.mulVecLin ≤ Submodule.span ℂ ({u, v} : Set (Fin d_U → ℂ)) ∧
      T.rank ≤ 2 ∧
      Matrix.trace T = (operatorPencilRadius hMU hNU : ℂ) ∧
      (∀ (d_V : ℕ) {M_V N_V : Matrix (Fin d_V) (Fin d_V) ℂ}
         (hMV : IsPD M_V) (hNV : IsPD N_V) (J : Matrix (Fin d_V) (Fin d_U) ℂ),
        ‖Matrix.trace (T * (Jᴴ * J))‖ ≤
          Real.sqrt (sandwichKappa hMU hMV J * sandwichKappa hNU hNV J) *
            operatorPencilRadius hMV hNV) := by
  let S := unitSphere d_U
  have hS_comp : IsCompact (S ×ˢ S) := (isCompact_unitSphere d_U).prod (isCompact_unitSphere d_U)
  have hS_ne : (S ×ˢ S).Nonempty := (unitSphere_nonempty hdU).prod (unitSphere_nonempty hdU)
  let φ : (Fin d_U → ℂ) × (Fin d_U → ℂ) → ℝ := fun p =>
    ‖vecInner (matSqrtPD hMU *ᵥ p.1) (matSqrtPD hNU *ᵥ p.2)‖
  have hφ_cont : Continuous φ :=
    continuous_norm.comp ((continuous_vecInner d_U).comp
      (((continuous_mulVec_mat (matSqrtPD hMU)).comp continuous_fst).prodMk
       ((continuous_mulVec_mat (matSqrtPD hNU)).comp continuous_snd)))
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hφ_cont.continuousOn
  have hφ_eq_R : φ (x₀, y₀) = operatorPencilRadius hMU hNU := by
    apply le_antisymm
    · exact le_csSup (bddAbove_operatorPencilRadius_set hMU hNU) ⟨x₀, y₀, hx₀, hy₀, rfl⟩
    · refine csSup_le ⟨φ (x₀, y₀), x₀, y₀, hx₀, hy₀, rfl⟩ ?_
      rintro t ⟨x, y, hx, hy, rfl⟩
      exact hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)
  -- Phase alignment so that `vecInner u v = (operatorPencilRadius hMU hNU : ℂ)`:
  let z₀ : ℂ := vecInner (matSqrtPD hMU *ᵥ x₀) (matSqrtPD hNU *ᵥ y₀)
  have hz₀_norm : ‖z₀‖ = operatorPencilRadius hMU hNU := hφ_eq_R
  let θ : ℂ := if z₀ = 0 then 1 else star z₀ / (‖z₀‖ : ℂ)
  have hθ_normSq : Complex.normSq θ = 1 := by
    dsimp [θ]
    split_ifs with hz
    · simp
    · have hn_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz
      rw [map_div₀, Complex.normSq_conj, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
      have hne : ‖z₀‖ * ‖z₀‖ ≠ 0 := mul_ne_zero (ne_of_gt hn_pos) (ne_of_gt hn_pos)
      rw [sq, div_self hne]
  let x := x₀
  let y := θ • y₀
  have hx_unit : IsUnitVec x := hx₀
  have hy_unit : IsUnitVec y := by
    change vecNormSq (θ • y₀) = 1
    rw [vecNormSq_smul, hθ_normSq, one_mul]
    exact hy₀
  have huv_eq : vecInner (matSqrtPD hMU *ᵥ x) (matSqrtPD hNU *ᵥ y) =
      (operatorPencilRadius hMU hNU : ℂ) := by
    rw [← hz₀_norm]
    change vecInner (matSqrtPD hMU *ᵥ x₀) (matSqrtPD hNU *ᵥ (θ • y₀)) = (‖z₀‖ : ℂ)
    rw [mulVec_smul, vecInner_smul_right]
    change θ * z₀ = (‖z₀‖ : ℂ)
    dsimp [θ]
    split_ifs with hz
    · rw [hz]; simp
    · have hn_ne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hsz : star z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star z₀ / (‖z₀‖ : ℂ) * z₀ = (star z₀ * z₀) / (‖z₀‖ : ℂ) := by ring
        _ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) / (‖z₀‖ : ℂ) := by rw [hsz]
        _ = (‖z₀‖ : ℂ) := by push_cast; field_simp [hn_ne]
  refine ⟨x, y, hx_unit, hy_unit, ?_⟩
  dsimp only
  let u := matSqrtPD hMU *ᵥ x
  let v := matSqrtPD hNU *ᵥ y
  let T := symOuterWitness u v
  have htrT : Matrix.trace T = (operatorPencilRadius hMU hNU : ℂ) := by
    change Matrix.trace (((1 : ℂ) / 2) • (outerProd u v + outerProd v u)) = _
    rw [trace_smul, trace_add, trace_outerProd, trace_outerProd, smul_eq_mul]
    have hvu : vecInner v u = (operatorPencilRadius hMU hNU : ℂ) := by
      rw [← star_vecInner, huv_eq]; simp
    rw [hvu, huv_eq]
    ring
  refine ⟨huv_eq, symOuterWitness_isHermitian u v, symOuterWitness_range_le_span u v,
    symOuterWitness_rank_le_two u v, htrT, ?_⟩
  intro d_V M_V N_V hMV hNV J
  -- Compute `Tr(T Jᴴ J) = (1/2) (⟨Jv, Ju⟩ + ⟨Ju, Jv⟩)` and bound its norm by `‖⟨Ju, Jv⟩‖`:
  have htr_J : Matrix.trace (T * (Jᴴ * J)) =
      ((1 : ℂ) / 2) * (vecInner (J *ᵥ v) (J *ᵥ u) + vecInner (J *ᵥ u) (J *ᵥ v)) := by
    change Matrix.trace ((((1 : ℂ) / 2) • (outerProd u v + outerProd v u)) * (Jᴴ * J)) = _
    rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add,
        trace_outerProd_conjTranspose_mul, trace_outerProd_conjTranspose_mul, smul_eq_mul]
  have hnorm_le_inner : ‖Matrix.trace (T * (Jᴴ * J))‖ ≤ ‖vecInner (J *ᵥ u) (J *ᵥ v)‖ := by
    rw [htr_J, norm_mul]
    have hhalf : ‖((1 : ℂ) / 2)‖ = (1 / 2 : ℝ) := by norm_num
    have hstar_norm : ‖vecInner (J *ᵥ v) (J *ᵥ u)‖ = ‖vecInner (J *ᵥ u) (J *ᵥ v)‖ := by
      rw [← star_vecInner, norm_star]
    calc
      ‖((1 : ℂ) / 2)‖ * ‖vecInner (J *ᵥ v) (J *ᵥ u) + vecInner (J *ᵥ u) (J *ᵥ v)‖
        ≤ (1 / 2 : ℝ) * (‖vecInner (J *ᵥ v) (J *ᵥ u)‖ + ‖vecInner (J *ᵥ u) (J *ᵥ v)‖) := by
          rw [hhalf]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖vecInner (J *ᵥ u) (J *ᵥ v)‖ := by rw [hstar_norm]; ring
  -- Insert `M_V^{1/2} M_V^{-1/2} = I` and `N_V^{1/2} N_V^{-1/2} = I`:
  let ξ : Fin d_V → ℂ := (matInvSqrtPD hMV * J * matSqrtPD hMU) *ᵥ x
  let η : Fin d_V → ℂ := (matInvSqrtPD hNV * J * matSqrtPD hNU) *ᵥ y
  have hJu : J *ᵥ u = matSqrtPD hMV *ᵥ ξ := by
    change J *ᵥ (matSqrtPD hMU *ᵥ x) = matSqrtPD hMV *ᵥ ((matInvSqrtPD hMV * J * matSqrtPD hMU) *ᵥ x)
    rw [mulVec_mulVec, mulVec_mulVec]
    congr 1
    calc
      J * matSqrtPD hMU = 1 * (J * matSqrtPD hMU) := (Matrix.one_mul _).symm
      _ = (matSqrtPD hMV * matInvSqrtPD hMV) * (J * matSqrtPD hMU) := by
          rw [matSqrtPD_mul_invSqrtPD hMV]
      _ = matSqrtPD hMV * (matInvSqrtPD hMV * J * matSqrtPD hMU) := by simp [Matrix.mul_assoc]
  have hJv : J *ᵥ v = matSqrtPD hNV *ᵥ η := by
    change J *ᵥ (matSqrtPD hNU *ᵥ y) = matSqrtPD hNV *ᵥ ((matInvSqrtPD hNV * J * matSqrtPD hNU) *ᵥ y)
    rw [mulVec_mulVec, mulVec_mulVec]
    congr 1
    calc
      J * matSqrtPD hNU = 1 * (J * matSqrtPD hNU) := (Matrix.one_mul _).symm
      _ = (matSqrtPD hNV * matInvSqrtPD hNV) * (J * matSqrtPD hNU) := by
          rw [matSqrtPD_mul_invSqrtPD hNV]
      _ = matSqrtPD hNV * (matInvSqrtPD hNV * J * matSqrtPD hNU) := by simp [Matrix.mul_assoc]
  have hnx : vecNorm x = 1 := isUnitVec_iff_vecNorm_eq_one.mp hx_unit
  have hny : vecNorm y = 1 := isUnitVec_iff_vecNorm_eq_one.mp hy_unit
  have hξ_le : vecNorm ξ ≤ Real.sqrt (sandwichKappa hMU hMV J) := by
    rw [sqrt_sandwichKappa]
    calc
      vecNorm ξ ≤ matOpNorm (matInvSqrtPD hMV * J * matSqrtPD hMU) * vecNorm x :=
        vecNorm_mulVec_le_matOpNorm _ x
      _ = matOpNorm (matInvSqrtPD hMV * J * matSqrtPD hMU) := by rw [hnx, mul_one]
  have hη_le : vecNorm η ≤ Real.sqrt (sandwichKappa hNU hNV J) := by
    rw [sqrt_sandwichKappa]
    calc
      vecNorm η ≤ matOpNorm (matInvSqrtPD hNV * J * matSqrtPD hNU) * vecNorm y :=
        vecNorm_mulVec_le_matOpNorm _ y
      _ = matOpNorm (matInvSqrtPD hNV * J * matSqrtPD hNU) := by rw [hny, mul_one]
  calc
    ‖Matrix.trace (T * (Jᴴ * J))‖ ≤ ‖vecInner (J *ᵥ u) (J *ᵥ v)‖ := hnorm_le_inner
    _ = ‖vecInner (matSqrtPD hMV *ᵥ ξ) (matSqrtPD hNV *ᵥ η)‖ := by rw [hJu, hJv]
    _ ≤ operatorPencilRadius hMV hNV * vecNorm ξ * vecNorm η := norm_vecInner_sqrtPD_le hMV hNV ξ η
    _ = (vecNorm ξ * vecNorm η) * operatorPencilRadius hMV hNV := by ring
    _ ≤ (Real.sqrt (sandwichKappa hMU hMV J) * Real.sqrt (sandwichKappa hNU hNV J)) *
          operatorPencilRadius hMV hNV := by
        refine mul_le_mul_of_nonneg_right ?_ (operatorPencilRadius_nonneg hMV hNV)
        exact mul_le_mul hξ_le hη_le (vecNorm_nonneg η) (Real.sqrt_nonneg _)
    _ = Real.sqrt (sandwichKappa hMU hMV J * sandwichKappa hNU hNV J) *
          operatorPencilRadius hMV hNV := by
        rw [Real.sqrt_mul (sandwichKappa_nonneg hMU hMV J)]

/-! ## 5. Complex-Coefficient Signed Reconstruction Transfer Theorem -/

/-- **Theorem B (Complex-Coefficient Signed Reconstruction Transfer Theorem)**:
    If a Hermitian matrix `T` satisfies `Tr T = r_U^h` and for every branch `J_j : ℂ^{d_U} → ℂ^{d_V j}`
    satisfies `‖Tr(T J_jᴴ J_j)‖ ≤ κ_j r_{V_j}^h`, then for **any complex coefficients** `t_j ∈ ℂ`
    forming a signed resolution of the identity `∑_j t_j J_jᴴ J_j = I_U`,
    `r_U^h ≤ ∑_j ‖t_j‖ κ_j r_{V_j}^h`! -/
theorem signed_reconstruction_bound_of_hermitian_witness
    {d_U : ℕ} {ι : Type*} [Fintype ι]
    {T : Matrix (Fin d_U) (Fin d_U) ℂ} (_hT : T.IsHermitian)
    {r_U_pow : ℝ} (htr : Matrix.trace T = (r_U_pow : ℂ))
    {d_V : ι → ℕ} (J : (j : ι) → Matrix (Fin (d_V j)) (Fin d_U) ℂ)
    (κ r_V_pow : ι → ℝ)
    (hbranch : ∀ j : ι, ‖Matrix.trace (T * ((J j)ᴴ * J j))‖ ≤ κ j * r_V_pow j)
    (t : ι → ℂ)
    (hdecomp : ∑ j : ι, t j • ((J j)ᴴ * J j) = (1 : Matrix (Fin d_U) (Fin d_U) ℂ)) :
    r_U_pow ≤ ∑ j : ι, ‖t j‖ * κ j * r_V_pow j := by
  have htr_sum : Matrix.trace T = ∑ j : ι, t j * Matrix.trace (T * ((J j)ᴴ * J j)) := by
    calc
      Matrix.trace T = Matrix.trace (T * 1) := by rw [Matrix.mul_one]
      _ = Matrix.trace (T * ∑ j : ι, t j • ((J j)ᴴ * J j)) := by rw [hdecomp]
      _ = Matrix.trace (∑ j : ι, t j • (T * ((J j)ᴴ * J j))) := by
          rw [Matrix.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Matrix.mul_smul T (t j) _
      _ = ∑ j : ι, t j * Matrix.trace (T * ((J j)ᴴ * J j)) := by
          rw [trace_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [trace_smul, smul_eq_mul]
  calc
    r_U_pow = (Matrix.trace T).re := by rw [htr, Complex.ofReal_re]
    _ ≤ ‖Matrix.trace T‖ := Complex.re_le_norm _
    _ = ‖∑ j : ι, t j * Matrix.trace (T * ((J j)ᴴ * J j))‖ := by rw [htr_sum]
    _ ≤ ∑ j : ι, ‖t j * Matrix.trace (T * ((J j)ᴴ * J j))‖ := norm_sum_le _ _
    _ = ∑ j : ι, ‖t j‖ * ‖Matrix.trace (T * ((J j)ᴴ * J j))‖ := by
        refine Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ ∑ j : ι, ‖t j‖ * (κ j * r_V_pow j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbranch j) (norm_nonneg (t j))
    _ = ∑ j : ι, ‖t j‖ * κ j * r_V_pow j := by
        refine Finset.sum_congr rfl fun j _ => by ring

/-- **Combined Spectral-Kernel Signed Reconstruction Corollary**:
    Every positive-definite spectral-kernel geometric operator norm `R_U(M, N)` satisfies the
    complex-coefficient signed reconstruction inequality across arbitrary finite target branches! -/
theorem operatorPencilRadius_signed_reconstruction_bound
    {d_U : ℕ} (hdU : 0 < d_U)
    {M_U N_U : Matrix (Fin d_U) (Fin d_U) ℂ} (hMU : IsPD M_U) (hNU : IsPD N_U)
    {ι : Type*} [Fintype ι] {d_V : ι → ℕ}
    {M_V N_V : (j : ι) → Matrix (Fin (d_V j)) (Fin (d_V j)) ℂ}
    (hMV : ∀ j : ι, IsPD (M_V j)) (hNV : ∀ j : ι, IsPD (N_V j))
    (J : (j : ι) → Matrix (Fin (d_V j)) (Fin d_U) ℂ)
    (t : ι → ℂ)
    (hdecomp : ∑ j : ι, t j • ((J j)ᴴ * J j) = (1 : Matrix (Fin d_U) (Fin d_U) ℂ)) :
    operatorPencilRadius hMU hNU ≤
      ∑ j : ι, ‖t j‖ *
        Real.sqrt (sandwichKappa hMU (hMV j) (J j) * sandwichKappa hNU (hNV j) (J j)) *
        operatorPencilRadius (hMV j) (hNV j) := by
  obtain ⟨x, y, _, _, _, hTH, _, _, htrT, hbound⟩ :=
    exists_rank_le_two_hermitian_dual_witness hdU hMU hNU
  exact signed_reconstruction_bound_of_hermitian_witness hTH htrT J
    (fun j => Real.sqrt (sandwichKappa hMU (hMV j) (J j) * sandwichKappa hNU (hNV j) (J j)))
    (fun j => operatorPencilRadius (hMV j) (hNV j))
    (fun j => hbound (d_V j) (hMV j) (hNV j) (J j))
    t hdecomp

end ExpErrorSpectralKernel
