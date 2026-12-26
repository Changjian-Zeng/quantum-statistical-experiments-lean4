module

public import QuantumUnified.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Binary (`h = 2`) Fidelity & Gram Rigidity Catalytic Cancellation (`Section 02` / `Section 05` Baseline)

Formalizes on `QuantumUnified/Basic.lean` why `h = 2` binary quantum experiments cannot
break fidelity / Gram overlap barriers via independent-return catalysts:
1. **PSD Kernel & Support Invariance Lemmas**: Elementary quadratic-form proofs (zero spectral
   theory) that `IsPSD A → (vecQuad A x).re = 0 → A *ᵥ x = 0`, and that `Φ(|ψ⟩⟨ψ| ⊗ C) = |φ⟩⟨φ| ⊗ C`
   forces every Kraus image `K_k (ψ ⊗ u)` (`u ∈ (ker C)⊥`) to factor as `φ ⊗ g_k(u)` with
   `g_k(u) ∈ (ker C)⊥`;
2. **Exact Support-Cosine (`‖G‖ = μ > 0`) Catalytic Cancellation (`Section 05 Main II §2`)**:
   For any binary pure-state experiments `X_ψ = (|ψ_0⟩⟨ψ_0|, |ψ_1⟩⟨ψ_1|)` and
   `Y_φ = (|φ_0⟩⟨φ_0|, |φ_1⟩⟨φ_1|)`, and **any** finite-dimensional pairwise non-orthogonal
   mixed-state catalyst `C : Experiment 2 d_c` (`IsPairwiseNonOrthogonal C`, no same-support
   assumption required!), independent-return catalytic conversion `CatalyticConvertibleWith X_ψ Y_φ C`
   forces `|⟨ψ_0, ψ_1⟩| ≤ |⟨φ_0, φ_1⟩|`;
3. **Asymptotic `n → m` Tensor-Power Rate Rigidity for `h = 2`**:
   Whenever `0 < |⟨φ_0, φ_1⟩| < |⟨ψ_0, ψ_1⟩| < 1`, for all `n, m ≥ 1` with
   `m / n > log |⟨ψ_0, ψ_1⟩| / log |⟨φ_0, φ_1⟩|` (including single-shot `1 → 1` and equal-block
   `n → n`), NO pairwise non-orthogonal finite-dimensional quantum catalyst can enable
   `CatalyticConvertible (expTensorPow X_ψ n) (expTensorPow Y_φ m)`!
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.MultiCatalysis

open Matrix BigOperators QuantumUnified
open scoped ComplexConjugate

/-! ## 1. Pure-State Projections, Inner Products, and Cauchy-Schwarz on `ℂ^d` -/

/-- Standard Hermitian inner product `⟨u, w⟩ = ∑ i, conj (u i) * w i = star u ⬝ᵥ w`. -/
def vecInner {d : ℕ} (u w : Fin d → ℂ) : ℂ :=
  star u ⬝ᵥ w

/-- Squared Euclidean norm `‖u‖² = ∑ i, normSq (u i)`. -/
def vecNormSq {d : ℕ} (u : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, Complex.normSq (u i)

/-- Modulus `|z| = √(normSq z)` on `ℂ`. -/
def cMod (z : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq z)

/-- Unit vector predicate `‖u‖² = 1`. -/
def IsUnitVec {d : ℕ} (u : Fin d → ℂ) : Prop :=
  vecNormSq u = 1

/-- Rank-one pure state projection `|u⟩⟨u|` with `(pureProj u) i j = u i * conj (u j)`. -/
def pureProj {d : ℕ} (u : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => u i * star (u j)

/-- Bundled 2-hypothesis pure-state experiment `(|u₀⟩⟨u₀|, |u₁⟩⟨u₁|)`. -/
def purePairExp {d : ℕ} (u₀ u₁ : Fin d → ℂ) : Experiment 2 d :=
  ![pureProj u₀, pureProj u₁]

lemma cMod_nonneg (z : ℂ) : 0 ≤ cMod z := Real.sqrt_nonneg _

lemma cMod_zero : cMod 0 = 0 := by simp [cMod]

lemma cMod_mul (z w : ℂ) : cMod (z * w) = cMod z * cMod w := by
  unfold cMod
  rw [map_mul, Real.sqrt_mul (Complex.normSq_nonneg z)]

lemma cMod_pow (z : ℂ) : ∀ n : ℕ, cMod (z ^ n) = (cMod z) ^ n
  | 0 => by simp [cMod]
  | n + 1 => by rw [pow_succ, cMod_mul, cMod_pow z n, pow_succ]

lemma cMod_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < cMod z :=
  Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz)

lemma re_le_cMod (z : ℂ) : z.re ≤ cMod z := by
  unfold cMod
  rw [Complex.normSq_apply]
  have hle : z.re ≤ Real.sqrt (z.re * z.re) := by
    rw [← sq, Real.sqrt_sq_eq_abs]
    exact le_abs_self z.re
  exact le_trans hle (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.im]))

lemma cMod_add_le (z w : ℂ) : cMod (z + w) ≤ cMod z + cMod w := by
  have hsq : (cMod (z + w)) ^ 2 ≤ (cMod z + cMod w) ^ 2 := by
    unfold cMod
    rw [Real.sq_sqrt (Complex.normSq_nonneg (z + w))]
    have hexp : (Real.sqrt (Complex.normSq z) + Real.sqrt (Complex.normSq w)) ^ 2 =
        Complex.normSq z + Complex.normSq w +
        2 * (Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq w)) := by
      calc
        (Real.sqrt (Complex.normSq z) + Real.sqrt (Complex.normSq w)) ^ 2
            = (Real.sqrt (Complex.normSq z)) ^ 2 + (Real.sqrt (Complex.normSq w)) ^ 2 +
              2 * (Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq w)) := by ring
        _ = Complex.normSq z + Complex.normSq w +
              2 * (Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq w)) := by
            rw [Real.sq_sqrt (Complex.normSq_nonneg z), Real.sq_sqrt (Complex.normSq_nonneg w)]
    rw [hexp]
    have hns : Complex.normSq (z + w) =
        Complex.normSq z + Complex.normSq w + 2 * (z * star w).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hns]
    have hre : (z * star w).re ≤ cMod (z * star w) := re_le_cMod (z * star w)
    rw [cMod_mul] at hre
    have hsw : cMod (star w) = cMod w := by unfold cMod; simp [RCLike.star_def]
    rw [hsw] at hre
    unfold cMod at hre
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg (cMod_nonneg z) (cMod_nonneg w)) hsq

lemma cMod_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    cMod (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cMod (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cMod_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (cMod_add_le _ _) (add_le_add_right ih _)

lemma vecNormSq_nonneg {d : ℕ} (u : Fin d → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)

lemma vecNormSq_eq_zero_iff {d : ℕ} (u : Fin d → ℂ) : vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin d)), Complex.normSq (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (u i))).mp h
    ext i
    exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
  · rintro rfl; simp [vecNormSq]

lemma vecNormSq_pos_of_ne_zero {d : ℕ} {u : Fin d → ℂ} (hu : u ≠ 0) : 0 < vecNormSq u :=
  lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm ((vecNormSq_eq_zero_iff u).not.mpr hu))

lemma vecInner_self {d : ℕ} (u : Fin d → ℂ) :
    vecInner u u = (vecNormSq u : ℂ) := by
  unfold vecInner vecNormSq dotProduct
  simp only [Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj]

lemma vecInner_conj_symm {d : ℕ} (u w : Fin d → ℂ) :
    star (vecInner u w) = vecInner w u := by
  unfold vecInner dotProduct
  simp only [Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vecInner_add_right {d : ℕ} (u w₁ w₂ : Fin d → ℂ) :
    vecInner u (w₁ + w₂) = vecInner u w₁ + vecInner u w₂ :=
  dotProduct_add _ _ _

lemma vecInner_add_left {d : ℕ} (u₁ u₂ w : Fin d → ℂ) :
    vecInner (u₁ + u₂) w = vecInner u₁ w + vecInner u₂ w := by
  unfold vecInner; rw [star_add, add_dotProduct]

lemma vecInner_smul_right {d : ℕ} (u : Fin d → ℂ) (c : ℂ) (w : Fin d → ℂ) :
    vecInner u (c • w) = c * vecInner u w := by
  unfold vecInner dotProduct
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecInner_smul_left {d : ℕ} (c : ℂ) (u w : Fin d → ℂ) :
    vecInner (c • u) w = star c * vecInner u w := by
  unfold vecInner dotProduct
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecNormSq_smul {d : ℕ} (c : ℂ) (u : Fin d → ℂ) :
    vecNormSq (c • u) = Complex.normSq c * vecNormSq u := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [map_mul]

/-- Elementary Cauchy-Schwarz on `ℂ^d`: `normSq ⟨u, w⟩ ≤ ‖u‖² * ‖w‖²`. -/
lemma vecInner_cauchy_schwarz {d : ℕ} (u w : Fin d → ℂ) :
    Complex.normSq (vecInner u w) ≤ vecNormSq u * vecNormSq w := by
  by_cases hw : w = 0
  · subst hw; simp [vecInner, vecNormSq]
  · have hw_pos : 0 < vecNormSq w := vecNormSq_pos_of_ne_zero hw
    let c : ℂ := vecInner w u / (vecNormSq w : ℂ)
    have hnn : 0 ≤ vecNormSq (u - c • w) := vecNormSq_nonneg _
    have hexp : (vecNormSq (u - c • w) : ℂ) =
        (vecNormSq u : ℂ) - (Complex.normSq (vecInner u w) : ℂ) / (vecNormSq w : ℂ) := by
      rw [← vecInner_self]
      have hsub : u - c • w = u + (-c) • w := by rw [sub_eq_add_neg, neg_smul]
      rw [hsub, vecInner_add_left, vecInner_add_right, vecInner_add_right,
        vecInner_smul_right, vecInner_smul_left, vecInner_smul_right, vecInner_smul_left,
        vecInner_self, vecInner_self]
      have hwu : vecInner w u = star (vecInner u w) := (vecInner_conj_symm u w).symm
      have hne : (vecNormSq w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)
      dsimp [c]
      simp only [hwu, RCLike.star_def, map_neg, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      have hns : (starRingEnd ℂ) (vecInner u w) * vecInner u w =
          (Complex.normSq (vecInner u w) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      field_simp [hne]
      linear_combination -hns
    have hre := congrArg Complex.re hexp
    simp only [Complex.ofReal_re, Complex.sub_re] at hre
    have hre_div : ((Complex.normSq (vecInner u w) : ℂ) / (vecNormSq w : ℂ)).re =
        Complex.normSq (vecInner u w) / vecNormSq w := by
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre_div] at hre
    have hle : Complex.normSq (vecInner u w) / vecNormSq w ≤ vecNormSq u := by linarith
    rwa [div_le_iff₀ hw_pos] at hle

lemma cMod_vecInner_le {d : ℕ} (u w : Fin d → ℂ) :
    cMod (vecInner u w) ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq w) := by
  unfold cMod
  rw [← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt (vecInner_cauchy_schwarz u w)

/-- Real finite-sum Cauchy-Schwarz: `(∑ i, a i * b i)² ≤ (∑ i, a i²) * (∑ i, b i²)`. -/
lemma real_sum_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  by_cases hB : ∑ i ∈ s, b i ^ 2 = 0
  · have hall : ∀ i ∈ s, b i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hB
    have hsum0 : ∑ i ∈ s, a i * b i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hb0 : b i = 0 := sq_eq_zero_iff.mp (hall i hi)
      rw [hb0, mul_zero]
    rw [hsum0, hB]; norm_num
  · have hB_pos : 0 < ∑ i ∈ s, b i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (b i)) (Ne.symm hB)
    let t := (∑ i ∈ s, a i * b i) / (∑ i ∈ s, b i ^ 2)
    have hnn : 0 ≤ ∑ i ∈ s, (a i - t * b i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (a i - t * b i) ^ 2 =
        (∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) + t ^ 2 * (∑ i ∈ s, b i ^ 2) := by
      calc
        ∑ i ∈ s, (a i - t * b i) ^ 2
            = ∑ i ∈ s, (a i ^ 2 - 2 * t * (a i * b i) + t ^ 2 * b i ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i ∈ s, a i ^ 2) - (∑ i ∈ s, 2 * t * (a i * b i)) +
            (∑ i ∈ s, t ^ 2 * b i ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp] at hnn
    have hsub : 2 * t * (∑ i ∈ s, a i * b i) - t ^ 2 * (∑ i ∈ s, b i ^ 2) =
        (∑ i ∈ s, a i * b i) ^ 2 / (∑ i ∈ s, b i ^ 2) := by
      dsimp [t]; field_simp [ne_of_gt hB_pos]; ring
    have hdiv : (∑ i ∈ s, a i * b i) ^ 2 / (∑ i ∈ s, b i ^ 2) ≤ ∑ i ∈ s, a i ^ 2 := by
      linarith
    rwa [div_le_iff₀ hB_pos] at hdiv

lemma vecInner_mulVec_eq_conjTranspose {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₂) (Fin d₁) ℂ) (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ) :
    vecInner (M *ᵥ u) v = vecInner u (Mᴴ *ᵥ v) := by
  simp only [vecInner, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecQuad_eq_vecInner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    vecQuad A u = vecInner u (A *ᵥ u) := rfl

/-- Elementary PSD Kernel Lemma: `IsPSD A → (vecQuad A x).re = 0 → A *ᵥ x = 0`. -/
lemma IsPSD.mulVec_eq_zero_of_vecQuad_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) {x : Fin d → ℂ} (hx : (vecQuad A x).re = 0) :
    A *ᵥ x = 0 := by
  by_contra hne
  let y := A *ᵥ x
  have hy_pos : 0 < vecNormSq y := vecNormSq_pos_of_ne_zero hne
  have hpoly : ∀ t : ℝ, 0 ≤ 2 * t * vecNormSq y + t ^ 2 * (vecQuad A y).re := by
    intro t
    have hq := hA.2 (x + (t : ℂ) • y)
    have hexp : vecQuad A (x + (t : ℂ) • y) =
        vecQuad A x + (t : ℂ) * (vecInner x (A *ᵥ y) + vecInner y (A *ᵥ x)) +
        ((t ^ 2 : ℝ) : ℂ) * vecQuad A y := by
      simp only [vecQuad_eq_vecInner, mulVec_add, mulVec_smul,
        vecInner_add_left, vecInner_add_right, vecInner_smul_left, vecInner_smul_right,
        RCLike.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hxy : vecInner x (A *ᵥ y) = (vecNormSq y : ℂ) := by
      conv_lhs => rw [← hA.1.eq]
      rw [← vecInner_mulVec_eq_conjTranspose]
      exact vecInner_self y
    have hyx : vecInner y (A *ᵥ x) = (vecNormSq y : ℂ) := vecInner_self y
    rw [hxy, hyx] at hexp
    have hre := congrArg Complex.re hexp
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hx, zero_add] at hre
    linarith [hq, hre]
  have hay_nn : 0 ≤ (vecQuad A y).re := hA.2 y
  by_cases hay0 : (vecQuad A y).re = 0
  · have h1 := hpoly (-1); rw [hay0] at h1; linarith
  · have hay_pos : 0 < (vecQuad A y).re := lt_of_le_of_ne hay_nn (Ne.symm hay0)
    have h1 := hpoly (-vecNormSq y / (vecQuad A y).re)
    have hsimp : 2 * (-vecNormSq y / (vecQuad A y).re) * vecNormSq y +
        (-vecNormSq y / (vecQuad A y).re) ^ 2 * (vecQuad A y).re =
        -(vecNormSq y ^ 2 / (vecQuad A y).re) := by
      field_simp [ne_of_gt hay_pos]; ring
    rw [hsimp] at h1
    have hpos : 0 < vecNormSq y ^ 2 / (vecQuad A y).re :=
      div_pos (sq_pos_of_pos hy_pos) hay_pos
    linarith

lemma vecQuad_pureProj {d : ℕ} (u v : Fin d → ℂ) :
    vecQuad (pureProj u) v = (Complex.normSq (vecInner u v) : ℂ) := by
  have hfactor : vecQuad (pureProj u) v = star (vecInner u v) * vecInner u v := by
    unfold vecQuad pureProj vecInner mulVec dotProduct
    simp only [Matrix.of_apply, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor, RCLike.star_def, mul_comm, Complex.mul_conj]

lemma pureProj_isPSD {d : ℕ} (u : Fin d → ℂ) : IsPSD (pureProj u) := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j; simp [pureProj, conjTranspose_apply, mul_comm]
  · rw [vecQuad_pureProj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

lemma pureProj_trace {d : ℕ} (u : Fin d → ℂ) :
    Matrix.trace (pureProj u) = (vecNormSq u : ℂ) := by
  unfold Matrix.trace Matrix.diag pureProj vecNormSq
  simp only [Matrix.of_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_sum]

lemma purePairExp_isValid {d : ℕ} {u₀ u₁ : Fin d → ℂ}
    (hu₀ : IsUnitVec u₀) (hu₁ : IsUnitVec u₁) :
    IsValidExperiment (purePairExp u₀ u₁) := by
  intro i; fin_cases i
  · dsimp [purePairExp]
    exact ⟨pureProj_isPSD u₀, by rw [pureProj_trace, hu₀, Complex.ofReal_one]⟩
  · dsimp [purePairExp]
    exact ⟨pureProj_isPSD u₁, by rw [pureProj_trace, hu₁, Complex.ofReal_one]⟩

lemma vecInner_vecTensor {d₁ d₂ : ℕ} (u₁ u₂ : Fin d₁ → ℂ) (w₁ w₂ : Fin d₂ → ℂ) :
    vecInner (vecTensor u₁ w₁) (vecTensor u₂ w₂) = vecInner u₁ u₂ * vecInner w₁ w₂ := by
  unfold vecInner vecTensor dotProduct
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Pi.star_apply, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma vecNormSq_vecTensor {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) :
    vecNormSq (vecTensor u w) = vecNormSq u * vecNormSq w := by
  have h := congrArg Complex.re (vecInner_self (vecTensor u w))
  rw [Complex.ofReal_re, vecInner_vecTensor, vecInner_self, vecInner_self,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h.symm

lemma pureProj_vecTensor {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) :
    pureProj (vecTensor u w) = pureProj u ⊗ₘ pureProj w := by
  ext p q
  simp only [pureProj, matTensor_apply, vecTensor, Matrix.of_apply, star_mul']
  ring

/-- `n`-fold tensor power of a vector `u^{⊗ n} : Fin (d ^ n) → ℂ`. -/
def vecTensorPow {d : ℕ} (u : Fin d → ℂ) : (n : ℕ) → Fin (d ^ n) → ℂ
  | 0 => fun _ => 1
  | n + 1 => vecTensor (vecTensorPow u n) u

lemma pureProj_vecTensorPow {d : ℕ} (u : Fin d → ℂ) :
    ∀ n : ℕ, pureProj (vecTensorPow u n) = matTensorPow (pureProj u) n
  | 0 => by
    change pureProj (fun _ : Fin 1 => (1 : ℂ)) = (1 : Matrix (Fin 1) (Fin 1) ℂ)
    ext i j
    fin_cases i; fin_cases j
    simp [pureProj]
  | n + 1 => by
    change pureProj (vecTensor (vecTensorPow u n) u) =
      matTensorPow (pureProj u) n ⊗ₘ pureProj u
    rw [pureProj_vecTensor, pureProj_vecTensorPow u n]

lemma expTensorPow_purePairExp {d : ℕ} (u₀ u₁ : Fin d → ℂ) (n : ℕ) :
    expTensorPow (purePairExp u₀ u₁) n =
      purePairExp (vecTensorPow u₀ n) (vecTensorPow u₁ n) := by
  ext i r c
  fin_cases i
  · change matTensorPow (pureProj u₀) n r c = pureProj (vecTensorPow u₀ n) r c
    rw [pureProj_vecTensorPow]
  · change matTensorPow (pureProj u₁) n r c = pureProj (vecTensorPow u₁ n) r c
    rw [pureProj_vecTensorPow]

lemma vecInner_vecTensorPow {d : ℕ} (u w : Fin d → ℂ) :
    ∀ n : ℕ, vecInner (vecTensorPow u n) (vecTensorPow w n) = (vecInner u w) ^ n
  | 0 => by
    change vecInner (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) = 1
    simp [vecInner, dotProduct]
  | n + 1 => by
    change vecInner (vecTensor (vecTensorPow u n) u) (vecTensor (vecTensorPow w n) w) =
      (vecInner u w) ^ (n + 1)
    rw [vecInner_vecTensor, vecInner_vecTensorPow u w n, pow_succ]

lemma isUnitVec_vecTensorPow {d : ℕ} {u : Fin d → ℂ} (hu : IsUnitVec u) :
    ∀ n : ℕ, IsUnitVec (vecTensorPow u n)
  | 0 => by
    change vecNormSq (fun _ : Fin 1 => (1 : ℂ)) = 1
    simp [vecNormSq]
  | n + 1 => by
    unfold IsUnitVec
    change vecNormSq (vecTensor (vecTensorPow u n) u) = 1
    rw [vecNormSq_vecTensor, isUnitVec_vecTensorPow hu n, hu, mul_one]

/-! ## 2. Support Subspace `(ker C)⊥` & Kraus Factorization (`Section 05 Main II §2`) -/

/-- Support subspace `(ker C)⊥ = { u : ∀ w, C w = 0 → ⟨w, u⟩ = 0 }`. -/
def InSupp {d_c : ℕ} (C : Matrix (Fin d_c) (Fin d_c) ℂ) (u : Fin d_c → ℂ) : Prop :=
  ∀ w : Fin d_c → ℂ, C *ᵥ w = 0 → vecInner w u = 0

lemma inSupp_mulVec {d_c : ℕ} {C : Matrix (Fin d_c) (Fin d_c) ℂ}
    (hC : C.IsHermitian) (x : Fin d_c → ℂ) :
    InSupp C (C *ᵥ x) := by
  intro w hw
  conv_lhs => rw [← hC.eq]
  rw [← vecInner_mulVec_eq_conjTranspose, hw]
  simp [vecInner]

lemma inSupp_smul {d_c : ℕ} {C : Matrix (Fin d_c) (Fin d_c) ℂ}
    {u : Fin d_c → ℂ} (hu : InSupp C u) (α : ℂ) :
    InSupp C (α • u) := by
  intro w hw
  rw [vecInner_smul_right, hu w hw, mul_zero]

/-- Partial inner product `⟨φ| ⊗ I : ℂ^{d₂ * d_c} → ℂ^{d_c}` projecting onto fiber `φ`. -/
def projFiber {d₂ d_c : ℕ} (φ : Fin d₂ → ℂ) (z : Fin (d₂ * d_c) → ℂ) : Fin d_c → ℂ :=
  fun b => ∑ a : Fin d₂, star (φ a) * z (finProdFinEquiv (a, b))

lemma vecInner_vecTensor_left {d₂ d_c : ℕ} (φ : Fin d₂ → ℂ) (w : Fin d_c → ℂ)
    (z : Fin (d₂ * d_c) → ℂ) :
    vecInner (vecTensor φ w) z = vecInner w (projFiber φ z) := by
  unfold vecInner vecTensor projFiber dotProduct
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Pi.star_apply, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pureProj_tensor_mulVec {d₁ d_c : ℕ} (ψ : Fin d₁ → ℂ)
    (C : Matrix (Fin d_c) (Fin d_c) ℂ) (z : Fin (d₁ * d_c) → ℂ) :
    (pureProj ψ ⊗ₘ C) *ᵥ z = vecTensor ψ (C *ᵥ projFiber ψ z) := by
  ext p
  simp only [mulVec, dotProduct, matTensor_apply, pureProj, vecTensor, projFiber, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => by dsimp; ring

lemma projFiber_vecTensor_self {d₁ d_c : ℕ} {ψ : Fin d₁ → ℂ} (hψ : IsUnitVec ψ)
    (y : Fin d_c → ℂ) :
    projFiber ψ (vecTensor ψ y) = y := by
  ext b
  unfold projFiber vecTensor
  simp only [Equiv.symm_apply_apply, ← mul_assoc, ← Finset.sum_mul]
  have h1 : ∑ a : Fin d₁, star (ψ a) * ψ a = 1 := by
    have hs := vecInner_self ψ
    unfold vecInner dotProduct at hs
    rw [hψ, Complex.ofReal_one] at hs
    exact hs
  rw [h1, one_mul]

lemma vecQuad_pureProj_tensor_psd {d₂ d_c : ℕ} (φ : Fin d₂ → ℂ)
    (C : Matrix (Fin d_c) (Fin d_c) ℂ) (v : Fin d₂ → ℂ) (w : Fin d_c → ℂ) :
    vecQuad (pureProj φ ⊗ₘ C) (vecTensor v w) =
      (Complex.normSq (vecInner φ v) : ℂ) * vecQuad C w := by
  rw [vecQuad_eq_vecInner, pureProj_tensor_mulVec, vecInner_vecTensor]
  have hproj : projFiber φ (vecTensor v w) = (vecInner φ v) • w := by
    ext b
    unfold projFiber vecTensor vecInner dotProduct
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hproj, mulVec_smul, vecInner_smul_right, ← mul_assoc]
  congr 1
  have hsym : vecInner v φ = star (vecInner φ v) := (vecInner_conj_symm φ v).symm
  rw [hsym, RCLike.star_def, mul_comm, Complex.mul_conj]

lemma isPSD_pureProj_tensor {d₁ d_c : ℕ} (ψ : Fin d₁ → ℂ)
    {C : Matrix (Fin d_c) (Fin d_c) ℂ} (hC : IsPSD C) :
    IsPSD (pureProj ψ ⊗ₘ C) := by
  have hconj : pureProj ψ ⊗ₘ C =
      matTensorRect (Matrix.of fun (i : Fin d₁) (_ : Fin 1) => ψ i)
        (1 : Matrix (Fin d_c) (Fin d_c) ℂ) *
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ C) *
      (matTensorRect (Matrix.of fun (i : Fin d₁) (_ : Fin 1) => ψ i)
        (1 : Matrix (Fin d_c) (Fin d_c) ℂ))ᴴ := by
    rw [matTensor_eq_rect, matTensor_eq_rect (1 : Matrix (Fin 1) (Fin 1) ℂ) C,
      matTensorRect_conjTranspose, matTensorRect_mul, matTensorRect_mul]
    congr 1
    · ext i j
      simp only [pureProj, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
        conjTranspose_apply, Fin.sum_univ_one, ite_true, mul_one]
    · simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]
  exact (isPSD_one_matTensor hC).conj _

lemma cptp_sum_vecInner {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) (x y : Fin d₁ → ℂ) :
    ∑ k : Fin Φ.r, vecInner (Φ.K k *ᵥ x) (Φ.K k *ᵥ y) = vecInner x y := by
  have hterm : ∀ k : Fin Φ.r,
      vecInner (Φ.K k *ᵥ x) (Φ.K k *ᵥ y) = vecInner x (((Φ.K k)ᴴ * Φ.K k) *ᵥ y) := by
    intro k
    rw [vecInner_mulVec_eq_conjTranspose, mulVec_mulVec]
  simp_rw [hterm]
  have hsum : ∑ k : Fin Φ.r, vecInner x (((Φ.K k)ᴴ * Φ.K k) *ᵥ y) =
      vecInner x ((∑ k : Fin Φ.r, (Φ.K k)ᴴ * Φ.K k) *ᵥ y) := by
    unfold vecInner mulVec dotProduct
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hsum, Φ.trace_preserving, one_mulVec]

/-- Kraus Factorization Lemma on `(ker C)⊥`:
    If `Φ(|ψ⟩⟨ψ| ⊗ C) = |φ⟩⟨φ| ⊗ C` with unit vectors `ψ, φ` and `IsPSD C`, then for every
    `u` in `InSupp C`:
    1. `Φ.K k *ᵥ (ψ ⊗ u) = φ ⊗ projFiber φ (Φ.K k *ᵥ (ψ ⊗ u))`;
    2. `InSupp C (projFiber φ (Φ.K k *ᵥ (ψ ⊗ u)))`;
    3. `∑ k, vecNormSq (projFiber φ (Φ.K k *ᵥ (ψ ⊗ u))) = vecNormSq u`. -/
lemma kraus_factor_inSupp
    {d₁ d₂ d_c : ℕ} (Φ : CPTPMap (d₁ * d_c) (d₂ * d_c))
    {ψ : Fin d₁ → ℂ} {φ : Fin d₂ → ℂ} {C : Matrix (Fin d_c) (Fin d_c) ℂ}
    (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) (hC : IsPSD C)
    (hmap : Φ.apply (pureProj ψ ⊗ₘ C) = pureProj φ ⊗ₘ C)
    {u : Fin d_c → ℂ} (hu : InSupp C u) :
    (∀ k : Fin Φ.r,
      Φ.K k *ᵥ vecTensor ψ u = vecTensor φ (projFiber φ (Φ.K k *ᵥ vecTensor ψ u)) ∧
      InSupp C (projFiber φ (Φ.K k *ᵥ vecTensor ψ u))) ∧
    (∑ k : Fin Φ.r, vecNormSq (projFiber φ (Φ.K k *ᵥ vecTensor ψ u)) = vecNormSq u) := by
  have hPC_psd := isPSD_pureProj_tensor ψ hC
  have hzero_pullback : ∀ (k : Fin Φ.r) (y : Fin (d₂ * d_c) → ℂ),
      (vecQuad (pureProj φ ⊗ₘ C) y).re = 0 → vecInner y (Φ.K k *ᵥ vecTensor ψ u) = 0 := by
    intro k y hy0
    have hlhs : (vecQuad (Φ.apply (pureProj ψ ⊗ₘ C)) y).re =
        ∑ j : Fin Φ.r, (vecQuad (pureProj ψ ⊗ₘ C) ((Φ.K j)ᴴ *ᵥ y)).re := by
      unfold CPTPMap.apply
      rw [vecQuad_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [vecQuad_conj]
    rw [hmap] at hlhs
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin Φ.r)),
        (vecQuad (pureProj ψ ⊗ₘ C) ((Φ.K j)ᴴ *ᵥ y)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hPC_psd.2 ((Φ.K j)ᴴ *ᵥ y))).mp (hlhs.symm.trans hy0)
    have hker := IsPSD.mulVec_eq_zero_of_vecQuad_eq_zero hPC_psd (hall k (Finset.mem_univ k))
    rw [pureProj_tensor_mulVec] at hker
    have hproj0 : C *ᵥ projFiber ψ ((Φ.K k)ᴴ *ᵥ y) = 0 := by
      have hp := congrArg (@projFiber d₁ d_c ψ) hker
      rw [projFiber_vecTensor_self hψ] at hp
      have hpz : @projFiber d₁ d_c ψ 0 = 0 := by ext b; simp [projFiber]
      rwa [hpz] at hp
    have hin : vecInner (projFiber ψ ((Φ.K k)ᴴ *ᵥ y)) u = 0 := hu _ hproj0
    have hsym : vecInner (vecTensor ψ u) ((Φ.K k)ᴴ *ᵥ y) = 0 := by
      rw [vecInner_vecTensor_left]
      have hs := congrArg star hin
      rwa [vecInner_conj_symm, star_zero] at hs
    rw [← vecInner_mulVec_eq_conjTranspose] at hsym
    have hs2 := congrArg star hsym
    rwa [vecInner_conj_symm, star_zero] at hs2
  have h1 : ∀ k : Fin Φ.r,
      Φ.K k *ᵥ vecTensor ψ u = vecTensor φ (projFiber φ (Φ.K k *ᵥ vecTensor ψ u)) ∧
      InSupp C (projFiber φ (Φ.K k *ᵥ vecTensor ψ u)) := by
    intro k
    set zk := Φ.K k *ᵥ vecTensor ψ u
    constructor
    · ext p
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
      let v : Fin d₂ → ℂ := Pi.single a 1 - (star (φ a)) • φ
      have hφv : vecInner φ v = 0 := by
        have hsub : v = Pi.single a 1 + (-star (φ a)) • φ := by
          dsimp [v]; rw [sub_eq_add_neg, neg_smul]
        rw [hsub, vecInner_add_right, vecInner_smul_right, vecInner_self, hφ, Complex.ofReal_one,
          mul_one]
        unfold vecInner dotProduct
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [Pi.single_eq_of_ne ha']
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      have hy0 : (vecQuad (pureProj φ ⊗ₘ C) (vecTensor v (Pi.single b 1))).re = 0 := by
        rw [vecQuad_pureProj_tensor_psd, hφv]; simp
      have hvan := hzero_pullback k (vecTensor v (Pi.single b 1)) hy0
      -- Evaluate `vecInner (vecTensor v (Pi.single b 1)) zk`:
      have heval : vecInner (vecTensor v (Pi.single b 1)) zk =
          zk (finProdFinEquiv (a, b)) - φ a * (projFiber φ zk) b := by
        have hv_split : vecTensor v (Pi.single b 1) =
            vecTensor (Pi.single a 1) (Pi.single b 1) +
            (-star (φ a)) • vecTensor φ (Pi.single b 1) := by
          ext q
          simp only [vecTensor, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hv_split, vecInner_add_left, vecInner_smul_left, star_neg, star_star]
        have hterm1 : vecInner (vecTensor (Pi.single a 1) (Pi.single b 1)) zk =
            zk (finProdFinEquiv (a, b)) := by
          unfold vecInner vecTensor dotProduct
          rw [← finProdFinEquiv.sum_comp]
          simp only [Equiv.symm_apply_apply, Pi.star_apply]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
            · intro hb; exact False.elim (hb (Finset.mem_univ b))
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b' _ => by simp [Pi.single_eq_of_ne ha']
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        have hterm2 : vecInner (Pi.single b 1) (projFiber φ zk) = (projFiber φ zk) b := by
          unfold vecInner dotProduct
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [Pi.single_eq_of_ne hb']
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        rw [hterm1, vecInner_vecTensor_left, hterm2]
        ring
      rw [heval] at hvan
      have heq := sub_eq_zero.mp hvan
      rw [heq]
      simp [vecTensor]
    · intro w hCw
      have hy0 : (vecQuad (pureProj φ ⊗ₘ C) (vecTensor φ w)).re = 0 := by
        rw [vecQuad_pureProj_tensor_psd, vecQuad_eq_vecInner, hCw]
        simp [vecInner]
      have hvan := hzero_pullback k (vecTensor φ w) hy0
      rwa [← vecInner_vecTensor_left]
  refine ⟨h1, ?_⟩
  have hiso := congrArg Complex.re (cptp_sum_vecInner Φ (vecTensor ψ u) (vecTensor ψ u))
  rw [Complex.re_sum, vecInner_self, Complex.ofReal_re, vecNormSq_vecTensor, hψ, one_mul] at hiso
  rw [← hiso]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h1 k).1, projFiber_vecTensor_self hφ, vecInner_self, Complex.ofReal_re,
    vecNormSq_vecTensor, hφ, one_mul]

/-! ## 3. Exact `h = 2` Support-Cosine Cancellation Theorem (`Section 05 Main II §2`) -/

/-- Set of unit-vector overlaps between `InSupp C₀` and `InSupp C₁`. -/
def supportOverlapSet {d_c : ℕ} (C₀ C₁ : Matrix (Fin d_c) (Fin d_c) ℂ) : Set ℝ :=
  { r : ℝ | ∃ u v : Fin d_c → ℂ,
    InSupp C₀ u ∧ InSupp C₁ v ∧ IsUnitVec u ∧ IsUnitVec v ∧ r = cMod (vecInner u v) }

lemma unitize_inSupp {d_c : ℕ} {C : Matrix (Fin d_c) (Fin d_c) ℂ}
    {u : Fin d_c → ℂ} (hu : InSupp C u) (hne : u ≠ 0) :
    let u_hat := (((1 / Real.sqrt (vecNormSq u) : ℝ) : ℂ)) • u
    InSupp C u_hat ∧ IsUnitVec u_hat ∧
    u = ((Real.sqrt (vecNormSq u) : ℝ) : ℂ) • u_hat := by
  have hn_pos : 0 < vecNormSq u := vecNormSq_pos_of_ne_zero hne
  have hs_pos : 0 < Real.sqrt (vecNormSq u) := Real.sqrt_pos.mpr hn_pos
  set s := Real.sqrt (vecNormSq u)
  let u_hat := (((1 / s : ℝ) : ℂ)) • u
  refine ⟨inSupp_smul hu _, ?_, ?_⟩
  · unfold IsUnitVec
    rw [vecNormSq_smul]
    have hns : Complex.normSq ((1 / s : ℝ) : ℂ) = 1 / s ^ 2 := by
      rw [Complex.normSq_ofReal]; ring
    rw [hns, Real.sq_sqrt (le_of_lt hn_pos)]
    field_simp [ne_of_gt hn_pos]
  · ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1_r : s * (1 / s) = 1 := by field_simp [ne_of_gt hs_pos]
    have h1 : ((s : ℝ) : ℂ) * ((1 / s : ℝ) : ℂ) = 1 := by exact_mod_cast h1_r
    rw [← mul_assoc, h1, one_mul]

lemma supportOverlapSet_pos_sSup {d_c : ℕ} {C₀ C₁ : Matrix (Fin d_c) (Fin d_c) ℂ}
    (hC₀ : IsPSD C₀) (hC₁ : IsPSD C₁)
    (htr : 0 < (Matrix.trace (C₀ * C₁)).re) :
    (supportOverlapSet C₀ C₁).Nonempty ∧
    BddAbove (supportOverlapSet C₀ C₁) ∧
    0 < sSup (supportOverlapSet C₀ C₁) := by
  have hbdd : BddAbove (supportOverlapSet C₀ C₁) := by
    refine ⟨1, ?_⟩
    rintro r ⟨u, v, _, _, hu1, hv1, rfl⟩
    calc
      cMod (vecInner u v) ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) :=
        cMod_vecInner_le u v
      _ = 1 := by rw [hu1, hv1, Real.sqrt_one, mul_one]
  -- Trace identity: Tr(C₀ * C₁) = ∑ i, ⟨C₀ *ᵥ e_i, C₁ *ᵥ e_i⟩ (since C₀ᴴ = C₀)
  have htr_sum : Matrix.trace (C₀ * C₁) =
      ∑ i : Fin d_c, vecInner (C₀ *ᵥ Pi.single i 1) (C₁ *ᵥ Pi.single i 1) := by
    unfold Matrix.trace Matrix.diag vecInner mulVec dotProduct
    simp only [Matrix.mul_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : star ((∑ k : Fin d_c, C₀ j k * (Pi.single i (1 : ℂ) : Fin d_c → ℂ) k)) = C₀ i j := by
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, mul_one]
        have hij := congrFun (congrFun hC₀.1.eq i) j
        simpa [conjTranspose_apply] using hij
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have h1 : (∑ k : Fin d_c, C₁ j k * (Pi.single i (1 : ℂ) : Fin d_c → ℂ) k) = C₁ j i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [h0, h1]
  have hexists : ∃ i : Fin d_c,
      vecInner (C₀ *ᵥ Pi.single i 1) (C₁ *ᵥ Pi.single i 1) ≠ 0 := by
    by_contra hall
    have hzero : Matrix.trace (C₀ * C₁) = 0 := by
      rw [htr_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hne
      exact hall ⟨i, hne⟩
    rw [hzero, Complex.zero_re] at htr
    linarith
  obtain ⟨i, hi_ne⟩ := hexists
  set u₀ := C₀ *ᵥ Pi.single i 1
  set v₀ := C₁ *ᵥ Pi.single i 1
  have hu₀_ne : u₀ ≠ 0 := fun h => hi_ne (by rw [h]; simp [vecInner])
  have hv₀_ne : v₀ ≠ 0 := fun h => hi_ne (by rw [h]; simp [vecInner])
  obtain ⟨hu_supp, hu_unit, hu_eq⟩ := unitize_inSupp (inSupp_mulVec hC₀.1 (Pi.single i 1)) hu₀_ne
  obtain ⟨hv_supp, hv_unit, hv_eq⟩ := unitize_inSupp (inSupp_mulVec hC₁.1 (Pi.single i 1)) hv₀_ne
  let u_hat := (((1 / Real.sqrt (vecNormSq u₀) : ℝ) : ℂ)) • u₀
  let v_hat := (((1 / Real.sqrt (vecNormSq v₀) : ℝ) : ℂ)) • v₀
  have huv_ne : vecInner u_hat v_hat ≠ 0 := by
    intro h0
    apply hi_ne
    have hu_eq' : u₀ = ((Real.sqrt (vecNormSq u₀) : ℝ) : ℂ) • u_hat := hu_eq
    have hv_eq' : v₀ = ((Real.sqrt (vecNormSq v₀) : ℝ) : ℂ) • v_hat := hv_eq
    rw [hu_eq', hv_eq', vecInner_smul_left, vecInner_smul_right, h0, mul_zero, mul_zero]
  have hmem : cMod (vecInner u_hat v_hat) ∈ supportOverlapSet C₀ C₁ :=
    ⟨u_hat, v_hat, hu_supp, hv_supp, hu_unit, hv_unit, rfl⟩
  exact ⟨⟨_, hmem⟩, hbdd, lt_of_lt_of_le (cMod_pos_of_ne_zero huv_ne) (le_csSup hbdd hmem)⟩

/-- Main Single-Block `h = 2` Catalytic Cancellation Theorem (`Section 05 Main II §2`):
    For any unit vectors `ψ₀, ψ₁ ∈ ℂ^{d₁}`, `φ₀, φ₁ ∈ ℂ^{d₂}`, and **any** finite-dimensional
    pairwise non-orthogonal mixed-state catalyst `C : Experiment 2 d_c`,
    `CatalyticConvertibleWith (purePairExp ψ₀ ψ₁) (purePairExp φ₀ φ₁) C`
    forces `cMod (vecInner ψ₀ ψ₁) ≤ cMod (vecInner φ₀ φ₁)`! -/
theorem binary_pure_catalytic_cancellation
    {d₁ d₂ d_c : ℕ} {ψ₀ ψ₁ : Fin d₁ → ℂ} {φ₀ φ₁ : Fin d₂ → ℂ}
    (hψ₀ : IsUnitVec ψ₀) (hψ₁ : IsUnitVec ψ₁)
    (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    {C : Experiment 2 d_c} (hC : IsPairwiseNonOrthogonal C)
    (hconv : CatalyticConvertibleWith (purePairExp ψ₀ ψ₁) (purePairExp φ₀ φ₁) C) :
    cMod (vecInner ψ₀ ψ₁) ≤ cMod (vecInner φ₀ φ₁) := by
  by_cases hψ_zero : cMod (vecInner ψ₀ ψ₁) = 0
  · rw [hψ_zero]; exact cMod_nonneg _
  · have hψ_pos : 0 < cMod (vecInner ψ₀ ψ₁) :=
      lt_of_le_of_ne (cMod_nonneg _) (Ne.symm hψ_zero)
    rcases hconv with ⟨Φ, hΦ⟩
    have hΦ0 : Φ.apply (pureProj ψ₀ ⊗ₘ C 0) = pureProj φ₀ ⊗ₘ C 0 := hΦ 0
    have hΦ1 : Φ.apply (pureProj ψ₁ ⊗ₘ C 1) = pureProj φ₁ ⊗ₘ C 1 := hΦ 1
    have hC0_psd : IsPSD (C 0) := (hC.2.1 0).1
    have hC1_psd : IsPSD (C 1) := (hC.2.1 1).1
    obtain ⟨hne_set, hbdd, hμ_pos⟩ :=
      supportOverlapSet_pos_sSup hC0_psd hC1_psd (hC.2.2 0 1)
    set μ := sSup (supportOverlapSet (C 0) (C 1))
    -- Bound every element `r ∈ supportOverlapSet (C 0) (C 1)` by `(cMod ⟨φ₀,φ₁⟩ / cMod ⟨ψ₀,ψ₁⟩) * μ`
    have hbound_each : ∀ r ∈ supportOverlapSet (C 0) (C 1),
        r ≤ (cMod (vecInner φ₀ φ₁) / cMod (vecInner ψ₀ ψ₁)) * μ := by
      rintro r ⟨u, v, hu_s, hv_s, hu_u, hv_u, rfl⟩
      obtain ⟨hfac0, hsum0⟩ := kraus_factor_inSupp Φ hψ₀ hφ₀ hC0_psd hΦ0 hu_s
      obtain ⟨hfac1, hsum1⟩ := kraus_factor_inSupp Φ hψ₁ hφ₁ hC1_psd hΦ1 hv_s
      let g0 : Fin Φ.r → Fin d_c → ℂ := fun k => projFiber φ₀ (Φ.K k *ᵥ vecTensor ψ₀ u)
      let g1 : Fin Φ.r → Fin d_c → ℂ := fun k => projFiber φ₁ (Φ.K k *ᵥ vecTensor ψ₁ v)
      have hcross : vecInner ψ₀ ψ₁ * vecInner u v =
          vecInner φ₀ φ₁ * ∑ k : Fin Φ.r, vecInner (g0 k) (g1 k) := by
        calc
          vecInner ψ₀ ψ₁ * vecInner u v
              = vecInner (vecTensor ψ₀ u) (vecTensor ψ₁ v) := (vecInner_vecTensor _ _ _ _).symm
          _ = ∑ k : Fin Φ.r, vecInner (Φ.K k *ᵥ vecTensor ψ₀ u) (Φ.K k *ᵥ vecTensor ψ₁ v) :=
              (cptp_sum_vecInner Φ _ _).symm
          _ = ∑ k : Fin Φ.r, vecInner (vecTensor φ₀ (g0 k)) (vecTensor φ₁ (g1 k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [(hfac0 k).1, (hfac1 k).1]
          _ = ∑ k : Fin Φ.r, vecInner φ₀ φ₁ * vecInner (g0 k) (g1 k) :=
              Finset.sum_congr rfl fun k _ => vecInner_vecTensor _ _ _ _
          _ = vecInner φ₀ φ₁ * ∑ k : Fin Φ.r, vecInner (g0 k) (g1 k) :=
              (Finset.mul_sum _ _ _).symm
      -- Bound each term `cMod (vecInner (g0 k) (g1 k)) ≤ μ * √(vecNormSq (g0 k)) * √(vecNormSq (g1 k))`
      have hterm_le : ∀ k : Fin Φ.r,
          cMod (vecInner (g0 k) (g1 k)) ≤
            μ * (Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k))) := by
        intro k
        by_cases hg0 : g0 k = 0
        · rw [hg0]
          have h0 : vecInner (0 : Fin d_c → ℂ) (g1 k) = 0 := by simp [vecInner]
          rw [h0, cMod_zero, show vecNormSq (0 : Fin d_c → ℂ) = 0 by simp [vecNormSq],
            Real.sqrt_zero, zero_mul, mul_zero]
        · by_cases hg1 : g1 k = 0
          · rw [hg1]
            have h0 : vecInner (g0 k) (0 : Fin d_c → ℂ) = 0 := by simp [vecInner]
            rw [h0, cMod_zero, show vecNormSq (0 : Fin d_c → ℂ) = 0 by simp [vecNormSq],
              Real.sqrt_zero, mul_zero, mul_zero]
          · obtain ⟨hs0, hu0, heq0⟩ := unitize_inSupp (hfac0 k).2 hg0
            obtain ⟨hs1, hu1, heq1⟩ := unitize_inSupp (hfac1 k).2 hg1
            let g0_hat := (((1 / Real.sqrt (vecNormSq (g0 k)) : ℝ) : ℂ)) • g0 k
            let g1_hat := (((1 / Real.sqrt (vecNormSq (g1 k)) : ℝ) : ℂ)) • g1 k
            have hmem : cMod (vecInner g0_hat g1_hat) ∈ supportOverlapSet (C 0) (C 1) :=
              ⟨g0_hat, g1_hat, hs0, hs1, hu0, hu1, rfl⟩
            have hle_μ : cMod (vecInner g0_hat g1_hat) ≤ μ := le_csSup hbdd hmem
            have heq0' : g0 k = ((Real.sqrt (vecNormSq (g0 k)) : ℝ) : ℂ) • g0_hat := heq0
            have heq1' : g1 k = ((Real.sqrt (vecNormSq (g1 k)) : ℝ) : ℂ) • g1_hat := heq1
            conv_lhs => rw [heq0', heq1']
            rw [vecInner_smul_left, vecInner_smul_right, cMod_mul, cMod_mul]
            have hmod_real : ∀ x : ℝ, 0 ≤ x → cMod (star ((x : ℝ) : ℂ)) = x ∧ cMod ((x : ℝ) : ℂ) = x := by
              intro x hx
              constructor
              · unfold cMod
                simp [RCLike.star_def, Complex.normSq_ofReal, ← sq, Real.sqrt_sq hx]
              · unfold cMod
                simp [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hx]
            rw [(hmod_real _ (Real.sqrt_nonneg _)).1, (hmod_real _ (Real.sqrt_nonneg _)).2]
            have hnn_prod : 0 ≤ Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k)) :=
              mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            calc
              Real.sqrt (vecNormSq (g0 k)) *
                  (Real.sqrt (vecNormSq (g1 k)) * cMod (vecInner g0_hat g1_hat))
                  = cMod (vecInner g0_hat g1_hat) *
                    (Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k))) := by ring
              _ ≤ μ * (Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k))) :=
                  mul_le_mul_of_nonneg_right hle_μ hnn_prod
      -- Sum over k using real Cauchy-Schwarz:
      have hcs_sum : ∑ k : Fin Φ.r,
          Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k)) ≤ 1 := by
        have hsq := real_sum_cauchy_schwarz Finset.univ
          (fun k : Fin Φ.r => Real.sqrt (vecNormSq (g0 k)))
          (fun k : Fin Φ.r => Real.sqrt (vecNormSq (g1 k)))
        have hsA : ∑ k : Fin Φ.r, (Real.sqrt (vecNormSq (g0 k))) ^ 2 = 1 := by
          calc
            _ = ∑ k : Fin Φ.r, vecNormSq (g0 k) :=
              Finset.sum_congr rfl fun k _ => Real.sq_sqrt (vecNormSq_nonneg _)
            _ = vecNormSq u := hsum0
            _ = 1 := hu_u
        have hsB : ∑ k : Fin Φ.r, (Real.sqrt (vecNormSq (g1 k))) ^ 2 = 1 := by
          calc
            _ = ∑ k : Fin Φ.r, vecNormSq (g1 k) :=
              Finset.sum_congr rfl fun k _ => Real.sq_sqrt (vecNormSq_nonneg _)
            _ = vecNormSq v := hsum1
            _ = 1 := hv_u
        rw [hsA, hsB, mul_one] at hsq
        have hsum_nn : 0 ≤ ∑ k : Fin Φ.r,
            Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k)) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      have hmod_eq := congrArg cMod hcross
      rw [cMod_mul, cMod_mul] at hmod_eq
      have hprod_le : cMod (vecInner ψ₀ ψ₁) * cMod (vecInner u v) ≤
          cMod (vecInner φ₀ φ₁) * μ := by
        rw [hmod_eq]
        apply mul_le_mul_of_nonneg_left _ (cMod_nonneg _)
        calc
          cMod (∑ k : Fin Φ.r, vecInner (g0 k) (g1 k))
              ≤ ∑ k : Fin Φ.r, cMod (vecInner (g0 k) (g1 k)) := cMod_sum_le _ _
          _ ≤ ∑ k : Fin Φ.r,
              μ * (Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k))) :=
              Finset.sum_le_sum fun k _ => hterm_le k
          _ = μ * ∑ k : Fin Φ.r,
              Real.sqrt (vecNormSq (g0 k)) * Real.sqrt (vecNormSq (g1 k)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hcs_sum (le_of_lt hμ_pos)
          _ = μ := mul_one μ
      rw [div_mul_eq_mul_div, le_div_iff₀' hψ_pos]
      exact hprod_le
    have hμ_le : μ ≤ (cMod (vecInner φ₀ φ₁) / cMod (vecInner ψ₀ ψ₁)) * μ :=
      csSup_le hne_set hbound_each
    have h1_mul : 1 * μ ≤ (cMod (vecInner φ₀ φ₁) / cMod (vecInner ψ₀ ψ₁)) * μ := by
      simpa only [one_mul] using hμ_le
    have h1_le : 1 ≤ cMod (vecInner φ₀ φ₁) / cMod (vecInner ψ₀ ψ₁) :=
      le_of_mul_le_mul_right h1_mul hμ_pos
    rwa [le_div_iff₀ hψ_pos, one_mul] at h1_le

/-! ## 4. Asymptotic `n → m` Tensor-Power Rate Rigidity & Concrete Witness for `h = 2` -/

/-- `n → m` Tensor-Power Catalytic Overlap Cancellation for `h = 2`:
    If `(X_ψ)^{⊗ n}` converts to `(Y_φ)^{⊗ m}` with **any** finite-dimensional pairwise
    non-orthogonal mixed-state catalyst (`CatalyticConvertible`), then
    `|⟨ψ₀, ψ₁⟩|^n ≤ |⟨φ₀, φ₁⟩|^m`. -/
theorem binary_pure_catalytic_pow_cancellation
    {d₁ d₂ : ℕ} {ψ₀ ψ₁ : Fin d₁ → ℂ} {φ₀ φ₁ : Fin d₂ → ℂ}
    (hψ₀ : IsUnitVec ψ₀) (hψ₁ : IsUnitVec ψ₁)
    (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (n m : ℕ)
    (hconv : CatalyticConvertible
      (expTensorPow (purePairExp ψ₀ ψ₁) n)
      (expTensorPow (purePairExp φ₀ φ₁) m)) :
    (cMod (vecInner ψ₀ ψ₁)) ^ n ≤ (cMod (vecInner φ₀ φ₁)) ^ m := by
  rcases hconv with ⟨d_c, C, hC, hconvC⟩
  rw [expTensorPow_purePairExp, expTensorPow_purePairExp] at hconvC
  have hle := binary_pure_catalytic_cancellation
    (isUnitVec_vecTensorPow hψ₀ n) (isUnitVec_vecTensorPow hψ₁ n)
    (isUnitVec_vecTensorPow hφ₀ m) (isUnitVec_vecTensorPow hφ₁ m)
    hC hconvC
  rwa [vecInner_vecTensorPow, vecInner_vecTensorPow, cMod_pow, cMod_pow] at hle

/-- Single-shot (`1 → 1`) universal catalytic impossibility for `h = 2` pure-state pairs:
    whenever `|⟨φ₀, φ₁⟩| < |⟨ψ₀, ψ₁⟩|`, NO finite-dimensional pairwise non-orthogonal
    mixed-state catalyst can enable `X_ψ ⊗ C → Y_φ ⊗ C`! -/
theorem binary_pure_no_single_shot_catalytic
    {d₁ d₂ : ℕ} {ψ₀ ψ₁ : Fin d₁ → ℂ} {φ₀ φ₁ : Fin d₂ → ℂ}
    (hψ₀ : IsUnitVec ψ₀) (hψ₁ : IsUnitVec ψ₁)
    (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (hlt : cMod (vecInner φ₀ φ₁) < cMod (vecInner ψ₀ ψ₁)) :
    ¬ CatalyticConvertible (purePairExp ψ₀ ψ₁) (purePairExp φ₀ φ₁) := by
  rintro ⟨d_c, C, hC, hconvC⟩
  have hle := binary_pure_catalytic_cancellation hψ₀ hψ₁ hφ₀ hφ₁ hC hconvC
  linarith

/-- Asymptotic `n → m` rate rigidity theorem for `h = 2` pure-state experiments:
    whenever `0 < |⟨φ₀, φ₁⟩| < |⟨ψ₀, ψ₁⟩| < 1`, for all block lengths `n ≥ 1` and `m`
    with `m / n > log |⟨ψ₀, ψ₁⟩| / log |⟨φ₀, φ₁⟩|`, NO pairwise non-orthogonal catalyst
    of any finite dimension can enable `(X_ψ)^{⊗ n} ⊗ C → (Y_φ)^{⊗ m} ⊗ C`! -/
theorem binary_pure_catalytic_rate_obstruction
    {d₁ d₂ : ℕ} {ψ₀ ψ₁ : Fin d₁ → ℂ} {φ₀ φ₁ : Fin d₂ → ℂ}
    (hψ₀ : IsUnitVec ψ₀) (hψ₁ : IsUnitVec ψ₁)
    (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (hφ_pos : 0 < cMod (vecInner φ₀ φ₁))
    (hlt : cMod (vecInner φ₀ φ₁) < cMod (vecInner ψ₀ ψ₁))
    (hψ_lt1 : cMod (vecInner ψ₀ ψ₁) < 1)
    {n m : ℕ} (hn : 0 < n)
    (hrate : Real.log (cMod (vecInner ψ₀ ψ₁)) / Real.log (cMod (vecInner φ₀ φ₁)) <
      (m : ℝ) / (n : ℝ)) :
    ¬ CatalyticConvertible
      (expTensorPow (purePairExp ψ₀ ψ₁) n)
      (expTensorPow (purePairExp φ₀ φ₁) m) := by
  intro hconv
  have hpow := binary_pure_catalytic_pow_cancellation hψ₀ hψ₁ hφ₀ hφ₁ n m hconv
  have hψ_pos : 0 < cMod (vecInner ψ₀ ψ₁) := lt_trans hφ_pos hlt
  have hφ_lt1 : cMod (vecInner φ₀ φ₁) < 1 := lt_trans hlt hψ_lt1
  have hlogφ_neg : Real.log (cMod (vecInner φ₀ φ₁)) < 0 := Real.log_neg hφ_pos hφ_lt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pow : Real.log ((cMod (vecInner ψ₀ ψ₁)) ^ n) ≤
      Real.log ((cMod (vecInner φ₀ φ₁)) ^ m) :=
    Real.log_le_log (pow_pos hψ_pos n) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have h1 : Real.log (cMod (vecInner ψ₀ ψ₁)) / Real.log (cMod (vecInner φ₀ φ₁)) * (n : ℝ) <
      (m : ℝ) :=
    (lt_div_iff₀ hn_pos).mp hrate
  have h2 : (m : ℝ) * Real.log (cMod (vecInner φ₀ φ₁)) <
      (Real.log (cMod (vecInner ψ₀ ψ₁)) / Real.log (cMod (vecInner φ₀ φ₁)) * (n : ℝ)) *
        Real.log (cMod (vecInner φ₀ φ₁)) :=
    mul_lt_mul_of_neg_right h1 hlogφ_neg
  have hne : Real.log (cMod (vecInner φ₀ φ₁)) ≠ 0 := ne_of_lt hlogφ_neg
  have h3 : (Real.log (cMod (vecInner ψ₀ ψ₁)) / Real.log (cMod (vecInner φ₀ φ₁)) * (n : ℝ)) *
      Real.log (cMod (vecInner φ₀ φ₁)) =
      (n : ℝ) * Real.log (cMod (vecInner ψ₀ ψ₁)) := by
    field_simp [hne]
  linarith

/-! ### Concrete Non-Vacuity Rational Witness for `h = 2` (`4/5 > 3/5`) -/

/-- Explicit 2D unit vectors witnessing `h = 2` catalytic rigidity. -/
def binaryWitnessPsi0 : Fin 2 → ℂ := ![1, 0]
def binaryWitnessPsi1 : Fin 2 → ℂ := ![(4 : ℂ) / 5, (3 : ℂ) / 5]
def binaryWitnessPhi0 : Fin 2 → ℂ := ![1, 0]
def binaryWitnessPhi1 : Fin 2 → ℂ := ![(3 : ℂ) / 5, (4 : ℂ) / 5]

def binaryRigiditySourceExp : Experiment 2 2 :=
  purePairExp binaryWitnessPsi0 binaryWitnessPsi1

def binaryRigidityTargetExp : Experiment 2 2 :=
  purePairExp binaryWitnessPhi0 binaryWitnessPhi1

theorem binary_catalytic_rigidity_witness :
    IsValidExperiment binaryRigiditySourceExp ∧
    IsValidExperiment binaryRigidityTargetExp ∧
    ¬ ExactConvertible binaryRigiditySourceExp binaryRigidityTargetExp ∧
    ¬ CatalyticConvertible binaryRigiditySourceExp binaryRigidityTargetExp ∧
    (∀ n : ℕ, 0 < n →
      ¬ CatalyticConvertible
        (expTensorPow binaryRigiditySourceExp n)
        (expTensorPow binaryRigidityTargetExp n)) := by
  have hu_psi0 : IsUnitVec binaryWitnessPsi0 := by
    simp [IsUnitVec, vecNormSq, Fin.sum_univ_two, binaryWitnessPsi0]
  have hu_psi1 : IsUnitVec binaryWitnessPsi1 := by
    simp [IsUnitVec, vecNormSq, Fin.sum_univ_two, binaryWitnessPsi1, Complex.normSq_apply]
    norm_num
  have hu_phi0 : IsUnitVec binaryWitnessPhi0 := by
    simp [IsUnitVec, vecNormSq, Fin.sum_univ_two, binaryWitnessPhi0]
  have hu_phi1 : IsUnitVec binaryWitnessPhi1 := by
    simp [IsUnitVec, vecNormSq, Fin.sum_univ_two, binaryWitnessPhi1, Complex.normSq_apply]
    norm_num
  have hmod_psi : cMod (vecInner binaryWitnessPsi0 binaryWitnessPsi1) = 4 / 5 := by
    have hin : vecInner binaryWitnessPsi0 binaryWitnessPsi1 = ((4 / 5 : ℝ) : ℂ) := by
      simp [vecInner, dotProduct, Fin.sum_univ_two, binaryWitnessPsi0, binaryWitnessPsi1]
    rw [hin]
    unfold cMod
    rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq (by norm_num)]
  have hmod_phi : cMod (vecInner binaryWitnessPhi0 binaryWitnessPhi1) = 3 / 5 := by
    have hin : vecInner binaryWitnessPhi0 binaryWitnessPhi1 = ((3 / 5 : ℝ) : ℂ) := by
      simp [vecInner, dotProduct, Fin.sum_univ_two, binaryWitnessPhi0, binaryWitnessPhi1]
    rw [hin]
    unfold cMod
    rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq (by norm_num)]
  have hno_cat : ¬ CatalyticConvertible binaryRigiditySourceExp binaryRigidityTargetExp :=
    binary_pure_no_single_shot_catalytic hu_psi0 hu_psi1 hu_phi0 hu_phi1
      (by rw [hmod_phi, hmod_psi]; norm_num)
  have hno_exact : ¬ ExactConvertible binaryRigiditySourceExp binaryRigidityTargetExp := by
    intro hex
    apply hno_cat
    let C1 : Experiment 2 1 := fun _ => 1
    have hC1 : IsPairwiseNonOrthogonal C1 := by
      refine ⟨by norm_num, ?_, ?_⟩
      · intro i
        refine ⟨isPSD_one 1, ?_⟩
        simp [C1, Matrix.trace]
      · intro i j
        simp [C1, Matrix.trace]
    exact ⟨1, C1, hC1, hex.tensor (ExactConvertible.refl C1)⟩
  refine ⟨purePairExp_isValid hu_psi0 hu_psi1, purePairExp_isValid hu_phi0 hu_phi1,
    hno_exact, hno_cat, ?_⟩
  intro n hn hconv_n
  have hpow := binary_pure_catalytic_pow_cancellation hu_psi0 hu_psi1 hu_phi0 hu_phi1 n n hconv_n
  rw [hmod_psi, hmod_phi] at hpow
  have hlt_n : (3 / 5 : ℝ) ^ n < (4 / 5 : ℝ) ^ n :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (ne_of_gt hn)
  linarith

end QuantumUnified.MultiCatalysis
