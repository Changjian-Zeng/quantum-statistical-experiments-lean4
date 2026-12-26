module

public import ExpErrorSpectralKernel.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dual Physical CPTP Post-Processing and Half-Order Escape Bound

This module formalizes the dual physical channel post-processing structure and the half-order
asymptotic exponent-decay escape theorem for unified exponential-error quantum statistical targets:

1. **Spectral Functional Calculus & Finite-Kraus State-Preparation Combinators**:
   - Hermitian spectral functional calculus `hermFuncCalc`, positive semidefinite matrix square
     roots `matSqrt`, and convex combinations of valid/faithful quantum states;
   - Explicit finite-Kraus state-preparation channels `prepareCPTP`, convex channel mixtures
     `CPTPMap.convex2` / `CPTPMap.convex3`, and two-outcome measure-and-prepare channels
     `measureTwoAndPrepareCPTP`.
2. **Unified Exponential-Error Target & Dual Explicit `CPTPMap` Post-Processing**:
   - For `T_i = (1 - δ) P_i + (1 - λ) δ P_{1 - i} + λ δ Ω`, constructs two genuine finite-Kraus
     channels `depolPostProcessCPTP : CPTPMap d d` and `coinPostProcessCPTP : CPTPMap 2 d` mapping
     the depolarized target `U_i = (1 - δ') P_i + δ' Ω` (`δ' = λ δ / (1 - 2(1 - λ) δ)`) and the
     symmetric binary coin `C_0 = diag(1 - w, w), C_1 = diag(w, 1 - w)` (`w = (1 - λ) δ / (1 - λ δ)`)
     row-wise **exactly** onto `T_i`.
3. **Exact Prefactor-Free Effect-Test Variation & Helstrom Half-Trace-Norm Control**:
   - Proves `T` is a faithful quantum experiment whenever `Ω` is faithful, and proves both the
     quantum effect-test variation bound `∀ 0 ≼ E ≼ I, ‖Tr(E (T_i - P_i))‖ ≤ δ` and the exact
     spectral half-trace-norm bound `(1/2) ‖T_i - P_i‖₁ ≤ δ` with zero polynomial prefactors.
4. **Dual Data-Processing Monotone Bounds & Half-Order `-2 log 2` Escape Theorem**:
   - Simultaneous post-processing bounds `D(T) ≤ D(U)` and `D(T) ≤ D(C)` for every CPTP-monotone
     experiment divergence, classical log-likelihood ratio bound `log((1 - w)/w) ≤ -log δ - log(1 - λ)`,
     exact two-term symmetric binary reading factorization, and the asymptotic half-order escape
     limit `D_{s_n}(C(w_n)) - (n β - 2 log 2) → 0` as `n (s_n - 1/2) → 0` with `δ_n = e^{-n β}`
     and `λ_n = 1 / (n + 1)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExpErrorSpectralKernel

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate

/-! ## 1. Spectral Functional Calculus, PSD Square Roots, and State Convexity -/

/-- Elementary matrix unit `E_{a, b} = |a⟩⟨b|` on `Fin r × Fin c`. -/
def matUnit {r c : ℕ} (a : Fin r) (b : Fin c) : Matrix (Fin r) (Fin c) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

@[simp]
lemma matUnit_apply {r c : ℕ} (a i : Fin r) (b j : Fin c) :
    matUnit a b i j = if i = a ∧ j = b then 1 else 0 := rfl

lemma matUnit_conjTranspose {r c : ℕ} (a : Fin r) (b : Fin c) :
    (matUnit a b)ᴴ = matUnit b a := by
  ext i j
  simp only [conjTranspose_apply, matUnit_apply]
  by_cases h : j = a ∧ i = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

lemma eigenvalues_nonneg_of_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (i : Fin d) :
    0 ≤ hA.1.eigenvalues i := by
  rw [hA.1.eigenvalues_eq i]
  exact hA.2 _

lemma eigenvalues_pos_of_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (i : Fin d) :
    0 < hA.1.eigenvalues i := by
  rw [hA.1.eigenvalues_eq i]
  apply hA.2
  intro hzero
  have h1 := hA.1.star_eigenvectorUnitary_mulVec i
  rw [hzero, mulVec_zero] at h1
  have h2 := congrFun h1 i
  simp at h2

lemma isHermitian_diagonal_real {d : ℕ} (f : Fin d → ℝ) :
    (diagonal (fun i => (f i : ℂ))).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

lemma isPSD_diagonal_real {d : ℕ} {f : Fin d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    IsPSD (diagonal (fun i => (f i : ℂ))) := by
  refine ⟨isHermitian_diagonal_real f, fun v => ?_⟩
  have hq : (vecQuad (diagonal (fun i => (f i : ℂ))) v).re =
      ∑ i : Fin d, f i * Complex.normSq (v i) := by
    simp only [vecQuad, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : starRingEnd ℂ (v i) * ((f i : ℂ) * v i) =
        (f i : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
    rw [hm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (Complex.normSq_nonneg (v i))

lemma isPD_diagonal_real {d : ℕ} {f : Fin d → ℝ} (hf : ∀ i, 0 < f i) :
    IsPD (diagonal (fun i => (f i : ℂ))) := by
  refine ⟨isHermitian_diagonal_real f, fun v hv => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hq : (vecQuad (diagonal (fun i => (f i : ℂ))) v).re =
      ∑ i : Fin d, f i * Complex.normSq (v i) := by
    simp only [vecQuad, mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : starRingEnd ℂ (v i) * ((f i : ℂ) * v i) =
        (f i : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
    rw [hm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hq]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hf i)) (Complex.normSq_nonneg (v i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) (Complex.normSq_pos.mpr hi₀)⟩

/-- Spectral functional calculus `U * diag(f(λ_i)) * Uᴴ` on a Hermitian matrix `A`. -/
def hermFuncCalc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ

lemma hermFuncCalc_congr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : Fin d, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hermFuncCalc hA f = hermFuncCalc hA g := by
  unfold hermFuncCalc
  dsimp only
  have hd : (fun i : Fin d => (f (hA.eigenvalues i) : ℂ)) =
      (fun i : Fin d => (g (hA.eigenvalues i) : ℂ)) := by
    ext i; exact congrArg Complex.ofReal (hfg i)
  rw [hd]

lemma hermFuncCalc_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFuncCalc hA id = A := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  exact hspec.symm

lemma hermFuncCalc_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (hermFuncCalc hA f).IsHermitian := by
  unfold hermFuncCalc
  dsimp only
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_diagonal_real (fun i => f (hA.eigenvalues i))).eq, Matrix.mul_assoc]

lemma hermFuncCalc_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    hermFuncCalc hA f * hermFuncCalc hA g = hermFuncCalc hA (fun x => f x * g x) := by
  unfold hermFuncCalc
  dsimp only
  have hUU : (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ)
      = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
          (((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
            (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
          diagonal (fun i => (g (hA.eigenvalues i) : ℂ)))) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by
      rw [hUU, Matrix.one_mul, diagonal_mul_diagonal]
      have hd : (fun i : Fin d => (f (hA.eigenvalues i) : ℂ) * (g (hA.eigenvalues i) : ℂ)) =
          (fun i : Fin d => ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) := by
        ext i; simp
      rw [hd]

lemma hermFuncCalc_const_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFuncCalc hA (fun _ => 1) = 1 := by
  unfold hermFuncCalc
  dsimp only
  have h1 : diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma hermFuncCalc_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    IsPSD (hermFuncCalc hA f) := by
  unfold hermFuncCalc
  exact (isPSD_diagonal_real hf).conj _

lemma hermFuncCalc_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i, 0 < f (hA.eigenvalues i)) :
    IsPD (hermFuncCalc hA f) := by
  unfold hermFuncCalc
  dsimp only
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  refine ⟨hermFuncCalc_isHermitian hA f, fun v hv => ?_⟩
  rw [vecQuad_conj]
  apply (isPD_diagonal_real hf).2 (Uᴴ *ᵥ v)
  intro hzero
  apply hv
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  calc
    v = (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v := (one_mulVec v).symm
    _ = (U * Uᴴ) *ᵥ v := by rw [hUU]
    _ = U *ᵥ (Uᴴ *ᵥ v) := (mulVec_mulVec v U Uᴴ).symm
    _ = 0 := by rw [hzero, mulVec_zero]

lemma hermFuncCalc_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    Matrix.trace (hermFuncCalc hA f) = ∑ i : Fin d, (f (hA.eigenvalues i) : ℂ) := by
  unfold hermFuncCalc
  dsimp only
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle U _ Uᴴ, hUU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

/-- Unique positive semidefinite Hermitian square root `A^{1/2}` of a PSD matrix `A`. -/
def matSqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    Matrix (Fin d) (Fin d) ℂ :=
  hermFuncCalc hA.1 Real.sqrt

lemma matSqrt_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    (matSqrt hA).IsHermitian :=
  hermFuncCalc_isHermitian hA.1 Real.sqrt

lemma matSqrt_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    IsPSD (matSqrt hA) :=
  hermFuncCalc_isPSD hA.1 (fun _ => Real.sqrt_nonneg _)

lemma matSqrt_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    matSqrt hA * matSqrt hA = A := by
  unfold matSqrt
  rw [hermFuncCalc_mul]
  have hcongr : hermFuncCalc hA.1 (fun x => Real.sqrt x * Real.sqrt x) = hermFuncCalc hA.1 id := by
    refine hermFuncCalc_congr hA.1 fun i => ?_
    exact Real.mul_self_sqrt (eigenvalues_nonneg_of_isPSD hA i)
  rw [hcongr, hermFuncCalc_id]

lemma matSqrt_mul_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    matSqrt hA * (matSqrt hA)ᴴ = A := by
  rw [(matSqrt_isHermitian hA).eq, matSqrt_mul_self]

lemma IsPD.add_isPSD {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPSD B) : IsPD (A + B) := by
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  rw [vecQuad_add, Complex.add_re]
  exact add_pos_of_pos_of_nonneg (hA.2 v hv) (hB.2 v)

lemma IsPSD.add_isPD {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPD B) : IsPD (A + B) := by
  rw [add_comm]
  exact hB.add_isPSD hA

lemma IsPD.smul_real {d : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) : IsPD ((c : ℂ) • A) := by
  refine ⟨(hA.isPSD.smul_real (le_of_lt hc)).1, fun v hv => ?_⟩
  rw [vecQuad_smul_real]
  exact mul_pos hc (hA.2 v hv)

lemma IsDensityMatrix.convex2 {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    IsDensityMatrix ((a : ℂ) • A + (b : ℂ) • B) := by
  refine ⟨(hA.1.smul_real ha).add (hB.1.smul_real hb), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hA.2, hB.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact_mod_cast hab

lemma IsFaithfulState.convex2_right {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensityMatrix A) (hB : IsFaithfulState B) :
    IsFaithfulState ((a : ℂ) • A + (b : ℂ) • B) := by
  refine ⟨(hA.1.smul_real ha).add_isPD (hB.1.smul_real hb), ?_⟩
  exact (hA.convex2 ha (le_of_lt hb) hab hB.isDensityMatrix).2

lemma IsDensityMatrix.convex3 {d : ℕ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) (hC : IsDensityMatrix C) :
    IsDensityMatrix ((a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • C) := by
  refine ⟨((hA.1.smul_real ha).add (hB.1.smul_real hb)).add (hC.1.smul_real hc), ?_⟩
  rw [trace_add, trace_add, trace_smul, trace_smul, trace_smul,
      hA.2, hB.2, hC.2]
  simp only [smul_eq_mul, mul_one]
  exact_mod_cast habc

lemma IsFaithfulState.convex3_last {d : ℕ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (habc : a + b + c = 1)
    {A B C : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) (hC : IsFaithfulState C) :
    IsFaithfulState ((a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • C) := by
  refine ⟨((hA.1.smul_real ha).add (hB.1.smul_real hb)).add_isPD (hC.1.smul_real hc), ?_⟩
  exact (hA.convex3 ha hb (le_of_lt hc) habc hB hC.isDensityMatrix).2

/-! ## 2. Explicit Finite-Kraus Preparation, Mixture, and Measure-and-Prepare Channels -/

/-- Opaque wrapper around `matSqrt hρ.1` for a density matrix `ρ`, preventing `simp` from
    unfolding `IsDensityMatrix` inside dependent proof arguments. -/
def stateSqrt {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ) :
    Matrix (Fin d) (Fin d) ℂ :=
  matSqrt hρ.1

lemma stateSqrt_mul_conjTranspose {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) :
    stateSqrt ρ hρ * (stateSqrt ρ hρ)ᴴ = ρ :=
  matSqrt_mul_conjTranspose hρ.1

lemma stateSqrt_sum_norm_eq_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) :
    ∑ a : Fin d, ∑ i : Fin d, star (stateSqrt ρ hρ i a) * stateSqrt ρ hρ i a = 1 := by
  have h1 : (∑ a : Fin d, ∑ i : Fin d, star (stateSqrt ρ hρ i a) * stateSqrt ρ hρ i a) =
      Matrix.trace (stateSqrt ρ hρ * (stateSqrt ρ hρ)ᴴ) := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h1, stateSqrt_mul_conjTranspose ρ hρ, hρ.2]

/-- Explicit `d₂ * d₁`-Kraus state-preparation channel `Ψ_ρ(X) = (Tr X) ρ` for any density matrix `ρ`. -/
def prepareCPTP (d₁ : ℕ) {d₂ : ℕ} (ρ : Matrix (Fin d₂) (Fin d₂) ℂ) (hρ : IsDensityMatrix ρ) :
    CPTPMap d₁ d₂ where
  r := d₂ * d₁
  K := fun p =>
    let ab := finProdFinEquiv.symm p
    Matrix.of fun i j => if j = ab.2 then stateSqrt ρ hρ i ab.1 else 0
  trace_preserving := by
    have htrR := stateSqrt_sum_norm_eq_one ρ hρ
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    ext j j'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte]
      have hinner : ∀ a : Fin d₂,
          (∑ b : Fin d₁, ∑ i : Fin d₂,
            star (if j = b then stateSqrt ρ hρ i a else 0) *
              (if j = b then stateSqrt ρ hρ i a else 0)) =
          ∑ i : Fin d₂, star (stateSqrt ρ hρ i a) * stateSqrt ρ hρ i a := by
        intro a
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj
          have hjb : j ≠ b := Ne.symm hbj
          simp [hjb]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      simp_rw [hinner]
      exact htrR
    · simp only [hjj, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun i _ => ?_
      by_cases hjb : j = b
      · subst hjb
        have hj'j : j' ≠ j := Ne.symm hjj
        simp [hj'j]
      · simp [hjb]

lemma prepareCPTP_apply (d₁ : ℕ) {d₂ : ℕ} (ρ : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hρ : IsDensityMatrix ρ) (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (prepareCPTP d₁ ρ hρ).apply X = (Matrix.trace X) • ρ := by
  have hRR : stateSqrt ρ hρ * (stateSqrt ρ hρ)ᴴ = ρ := stateSqrt_mul_conjTranspose ρ hρ
  unfold CPTPMap.apply prepareCPTP
  dsimp only
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  ext i i'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ (a : Fin d₂) (b : Fin d₁),
      (∑ j' : Fin d₁,
        (∑ j : Fin d₁, (if j = b then stateSqrt ρ hρ i a else 0) * X j j') *
          star (if j' = b then stateSqrt ρ hρ i' a else 0)) =
      X b b * (stateSqrt ρ hρ i a * star (stateSqrt ρ hρ i' a)) := by
    intro a b
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]; ring
      · intro j _ hjb; simp [hjb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro j' _ hj'b; simp [hj'b]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hpull : (∑ b : Fin d₁, ∑ a : Fin d₂,
        X b b * (stateSqrt ρ hρ i a * star (stateSqrt ρ hρ i' a))) =
      (∑ b : Fin d₁, X b b) * (∑ a : Fin d₂, stateSqrt ρ hρ i a * star (stateSqrt ρ hρ i' a)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  rw [hpull]
  have hRR_entry : (∑ a : Fin d₂, stateSqrt ρ hρ i a * star (stateSqrt ρ hρ i' a)) = ρ i i' := by
    have h := congrFun (congrFun hRR i) i'
    simpa [Matrix.mul_apply, conjTranspose_apply] using h
  rw [hRR_entry]
  rfl

/-- Convex combination `(c₁ Φ₁ + c₂ Φ₂)` of two finite-Kraus CPTP channels. -/
def CPTPMap.convex2 {d₁ d₂ : ℕ} (Φ₁ Φ₂ : CPTPMap d₁ d₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    CPTPMap d₁ d₂ where
  r := Φ₁.r + Φ₂.r
  K := Fin.addCases
    (fun k₁ => (Real.sqrt c₁ : ℂ) • Φ₁.K k₁)
    (fun k₂ => (Real.sqrt c₂ : ℂ) • Φ₂.K k₂)
  trace_preserving := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Finset.smul_sum, Φ₁.trace_preserving, Φ₂.trace_preserving]
    have hsq1 : (Real.sqrt c₁ : ℂ) * (Real.sqrt c₁ : ℂ) = (c₁ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc₁
    have hsq2 : (Real.sqrt c₂ : ℂ) * (Real.sqrt c₂ : ℂ) = (c₂ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc₂
    rw [hsq1, hsq2, ← add_smul]
    have hc12 : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hsum
    rw [hc12, one_smul]

lemma CPTPMap.convex2_apply {d₁ d₂ : ℕ} (Φ₁ Φ₂ : CPTPMap d₁ d₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1)
    (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (Φ₁.convex2 Φ₂ hc₁ hc₂ hsum).apply X = (c₁ : ℂ) • Φ₁.apply X + (c₂ : ℂ) • Φ₂.apply X := by
  unfold CPTPMap.apply CPTPMap.convex2
  dsimp only
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum]
  have hsq1 : (Real.sqrt c₁ : ℂ) * (Real.sqrt c₁ : ℂ) = (c₁ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc₁
  have hsq2 : (Real.sqrt c₂ : ℂ) * (Real.sqrt c₂ : ℂ) = (c₂ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc₂
  rw [hsq1, hsq2]

/-- Three-branch convex combination `c₁ Φ₁ + c₂ Φ₂ + c₃ Φ₃` of finite-Kraus CPTP channels. -/
def CPTPMap.convex3 {d₁ d₂ : ℕ} (Φ₁ Φ₂ Φ₃ : CPTPMap d₁ d₂)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hsum : c₁ + c₂ + c₃ = 1) :
    CPTPMap d₁ d₂ where
  r := (Φ₁.r + Φ₂.r) + Φ₃.r
  K := Fin.addCases
    (Fin.addCases
      (fun k₁ => (Real.sqrt c₁ : ℂ) • Φ₁.K k₁)
      (fun k₂ => (Real.sqrt c₂ : ℂ) • Φ₂.K k₂))
    (fun k₃ => (Real.sqrt c₃ : ℂ) • Φ₃.K k₃)
  trace_preserving := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Finset.smul_sum, Φ₁.trace_preserving, Φ₂.trace_preserving, Φ₃.trace_preserving]
    have hsq1 : (Real.sqrt c₁ : ℂ) * (Real.sqrt c₁ : ℂ) = (c₁ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc₁
    have hsq2 : (Real.sqrt c₂ : ℂ) * (Real.sqrt c₂ : ℂ) = (c₂ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc₂
    have hsq3 : (Real.sqrt c₃ : ℂ) * (Real.sqrt c₃ : ℂ) = (c₃ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc₃
    rw [hsq1, hsq2, hsq3, ← add_smul, ← add_smul]
    have hc123 : (c₁ : ℂ) + (c₂ : ℂ) + (c₃ : ℂ) = 1 := by exact_mod_cast hsum
    rw [hc123, one_smul]

lemma CPTPMap.convex3_apply {d₁ d₂ : ℕ} (Φ₁ Φ₂ Φ₃ : CPTPMap d₁ d₂)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hsum : c₁ + c₂ + c₃ = 1) (X : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (Φ₁.convex3 Φ₂ Φ₃ hc₁ hc₂ hc₃ hsum).apply X =
      (c₁ : ℂ) • Φ₁.apply X + (c₂ : ℂ) • Φ₂.apply X + (c₃ : ℂ) • Φ₃.apply X := by
  unfold CPTPMap.apply CPTPMap.convex3
  dsimp only
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum]
  have hsq1 : (Real.sqrt c₁ : ℂ) * (Real.sqrt c₁ : ℂ) = (c₁ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc₁
  have hsq2 : (Real.sqrt c₂ : ℂ) * (Real.sqrt c₂ : ℂ) = (c₂ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc₂
  have hsq3 : (Real.sqrt c₃ : ℂ) * (Real.sqrt c₃ : ℂ) = (c₃ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc₃
  rw [hsq1, hsq2, hsq3]

/-- Explicit `2 d`-Kraus classical-to-quantum measure-and-prepare channel `M_2(ℂ) → M_d(ℂ)`
    reading computational-basis diagonals `σ 0 0, σ 1 1` and preparing states `ρ₀, ρ₁`. -/
def measureTwoAndPrepareCPTP {d : ℕ} (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : IsDensityMatrix ρ₀) (h₁ : IsDensityMatrix ρ₁) :
    CPTPMap 2 d where
  r := d + d
  K := Fin.addCases
    (fun a : Fin d => Matrix.of fun i (j : Fin 2) => if j = 0 then stateSqrt ρ₀ h₀ i a else 0)
    (fun a : Fin d => Matrix.of fun i (j : Fin 2) => if j = 1 then stateSqrt ρ₁ h₁ i a else 0)
  trace_preserving := by
    have htr₀ := stateSqrt_sum_norm_eq_one ρ₀ h₀
    have htr₁ := stateSqrt_sum_norm_eq_one ρ₁ h₁
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ext j j'
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    fin_cases j <;> fin_cases j'
    · simp only [Fin.zero_eta, ↓reduceIte, zero_ne_one, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact htr₀
    · simp [Fin.zero_eta, Fin.mk_one]
    · simp [Fin.zero_eta, Fin.mk_one]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      exact htr₁

lemma measureTwoAndPrepareCPTP_apply {d : ℕ} (ρ₀ ρ₁ : Matrix (Fin d) (Fin d) ℂ)
    (h₀ : IsDensityMatrix ρ₀) (h₁ : IsDensityMatrix ρ₁)
    (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    (measureTwoAndPrepareCPTP ρ₀ ρ₁ h₀ h₁).apply σ = σ 0 0 • ρ₀ + σ 1 1 • ρ₁ := by
  have hRR₀ : stateSqrt ρ₀ h₀ * (stateSqrt ρ₀ h₀)ᴴ = ρ₀ := stateSqrt_mul_conjTranspose ρ₀ h₀
  have hRR₁ : stateSqrt ρ₁ h₁ * (stateSqrt ρ₁ h₁)ᴴ = ρ₁ := stateSqrt_mul_conjTranspose ρ₁ h₁
  unfold CPTPMap.apply measureTwoAndPrepareCPTP
  dsimp only
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  ext i i'
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h01, h10, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, star_zero]
  have h0 : (∑ a : Fin d, stateSqrt ρ₀ h₀ i a * σ 0 0 * star (stateSqrt ρ₀ h₀ i' a)) =
      σ 0 0 * ∑ a : Fin d, stateSqrt ρ₀ h₀ i a * star (stateSqrt ρ₀ h₀ i' a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h1 : (∑ a : Fin d, stateSqrt ρ₁ h₁ i a * σ 1 1 * star (stateSqrt ρ₁ h₁ i' a)) =
      σ 1 1 * ∑ a : Fin d, stateSqrt ρ₁ h₁ i a * star (stateSqrt ρ₁ h₁ i' a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h0, h1]
  have he₀ : (∑ a : Fin d, stateSqrt ρ₀ h₀ i a * star (stateSqrt ρ₀ h₀ i' a)) = ρ₀ i i' := by
    have h := congrFun (congrFun hRR₀ i) i'
    simpa [Matrix.mul_apply, conjTranspose_apply] using h
  have he₁ : (∑ a : Fin d, stateSqrt ρ₁ h₁ i a * star (stateSqrt ρ₁ h₁ i' a)) = ρ₁ i i' := by
    have h := congrFun (congrFun hRR₁ i) i'
    simpa [Matrix.mul_apply, conjTranspose_apply] using h
  rw [he₀, he₁]

/-! ## 3. Unified Exponential-Error Target and Dual Physical `CPTPMap` Post-Processing -/

/-- Unified approximate 2-hypothesis output experiment:
    `T_i = (1 - δ) P_i + (1 - λ) δ P_{1 - i} + λ δ Ω`. -/
def unifiedApproxTarget {d : ℕ} (P : Experiment 2 d)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (δ lam : ℝ) : Experiment 2 d :=
  fun i =>
    ((1 - δ : ℝ) : ℂ) • P i +
    (((1 - lam) * δ : ℝ) : ℂ) • P (1 - i) +
    ((lam * δ : ℝ) : ℂ) • Ω

/-- Effective depolarization weight `δ' = λ δ / (1 - 2(1 - λ) δ)`. -/
def depolParam (δ lam : ℝ) : ℝ :=
  (lam * δ) / (1 - 2 * (1 - lam) * δ)

/-- Effective symmetric binary coin error weight `w = (1 - λ) δ / (1 - λ δ)`. -/
def coinWeight (δ lam : ℝ) : ℝ :=
  ((1 - lam) * δ) / (1 - lam * δ)

/-- Depolarized smoothed target experiment `U_i = (1 - δ') P_i + δ' Ω`. -/
def smoothedTarget {d : ℕ} (P : Experiment 2 d)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (δ lam : ℝ) : Experiment 2 d :=
  fun i =>
    ((1 - depolParam δ lam : ℝ) : ℂ) • P i +
    ((depolParam δ lam : ℝ) : ℂ) • Ω

/-- Symmetric binary classical coin experiment `C_0 = diag(1 - w, w), C_1 = diag(w, 1 - w)`. -/
def symmetricCoinExp (w : ℝ) : Experiment 2 2 :=
  fun i =>
    if i = 0 then diagonal ![(1 - w : ℂ), (w : ℂ)]
    else diagonal ![(w : ℂ), (1 - w : ℂ)]

lemma one_sub_two_mul_nonneg {δ lam : ℝ} (hlam_lt1 : lam < 1)
    (hδ_ub : δ < 1 / (2 * (1 - lam))) :
    0 < 1 - 2 * (1 - lam) * δ := by
  have ha : 0 < 2 * (1 - lam) := by linarith
  have hmul : 2 * (1 - lam) * δ < 1 := by
    have h1 := (lt_div_iff₀ ha).mp hδ_ub
    linarith
  linarith

lemma mixing_bounds_of_lt_inv_two_sub {δ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / (2 - lam)) :
    δ < 1 / (2 * (1 - lam)) ∧ δ < 1 ∧ lam * δ < 1 := by
  have h2sub : 0 < 2 - lam := by linarith
  have hmul : δ * (2 - lam) < 1 := (lt_div_iff₀ h2sub).mp hδ_lt
  have ha : 0 < 2 * (1 - lam) := by linarith
  refine ⟨(lt_div_iff₀ ha).mpr ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

lemma depolParam_pos {δ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ_ub : δ < 1 / (2 * (1 - lam))) :
    0 < depolParam δ lam := by
  unfold depolParam
  exact div_pos (mul_pos hlam0 hδ0) (one_sub_two_mul_nonneg hlam1 hδ_ub)

lemma depolParam_mem_Ioo {δ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / (2 - lam)) :
    depolParam δ lam ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := mixing_bounds_of_lt_inv_two_sub hlam0 hlam1 hδ0 hδ_lt
  have hden : 0 < 1 - 2 * (1 - lam) * δ := one_sub_two_mul_nonneg hlam1 hb.1
  refine ⟨depolParam_pos hlam0 hlam1 hδ0 hb.1, ?_⟩
  unfold depolParam
  rw [div_lt_one hden]
  have h2sub : 0 < 2 - lam := by linarith
  have hmul : δ * (2 - lam) < 1 := (lt_div_iff₀ h2sub).mp hδ_lt
  linarith

lemma coinWeight_mem_Ioo_half {δ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / (2 - lam)) :
    coinWeight δ lam ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hb := mixing_bounds_of_lt_inv_two_sub hlam0 hlam1 hδ0 hδ_lt
  have hden : 0 < 1 - lam * δ := by linarith [hb.2.2]
  have h2sub : 0 < 2 - lam := by linarith
  have hmul : δ * (2 - lam) < 1 := (lt_div_iff₀ h2sub).mp hδ_lt
  refine ⟨div_pos (mul_pos (by linarith) hδ0) hden, ?_⟩
  unfold coinWeight
  rw [div_lt_iff₀ hden]
  linarith

/-- Unified approximate target `T` is a physically valid experiment for `0 ≤ δ ≤ 1`, `0 ≤ λ ≤ 1`. -/
theorem unifiedApproxTarget_isValid {d : ℕ} {P : Experiment 2 d}
    {Ω : Matrix (Fin d) (Fin d) ℂ} {δ lam : ℝ}
    (hP : IsValidExperiment P) (hΩ : IsDensityMatrix Ω)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsValidExperiment (unifiedApproxTarget P Ω δ lam) := by
  intro i
  exact (hP i).convex3 (by linarith) (mul_nonneg (by linarith) hδ0) (mul_nonneg hlam0 hδ0)
    (by ring) (hP (1 - i)) hΩ

/-- Unified approximate target `T` is a faithful (full-rank) experiment whenever `Ω` is faithful
    and `0 < λ < 1`, `0 < δ ≤ 1`. -/
theorem unifiedApproxTarget_isFaithful {d : ℕ} {P : Experiment 2 d}
    {Ω : Matrix (Fin d) (Fin d) ℂ} {δ lam : ℝ}
    (hP : IsValidExperiment P) (hΩ : IsFaithfulState Ω)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsFaithfulExperiment (unifiedApproxTarget P Ω δ lam) := by
  intro i
  exact hΩ.convex3_last (by linarith) (mul_nonneg (by linarith) (le_of_lt hδ0))
    (mul_pos hlam0 hδ0) (by ring) (hP i) (hP (1 - i))

/-- Smoothed depolarized target `U` is a faithful experiment for `0 < δ < 1 / (2 - λ)`. -/
theorem smoothedTarget_isFaithful {d : ℕ} {P : Experiment 2 d}
    {Ω : Matrix (Fin d) (Fin d) ℂ} {δ lam : ℝ}
    (hP : IsValidExperiment P) (hΩ : IsFaithfulState Ω)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ_lt : δ < 1 / (2 - lam)) :
    IsFaithfulExperiment (smoothedTarget P Ω δ lam) := by
  have hdp := depolParam_mem_Ioo hlam0 hlam1 hδ0 hδ_lt
  intro i
  exact hΩ.convex2_right (by linarith [hdp.2]) hdp.1 (by ring) (hP i)

/-- Symmetric binary classical coin experiment `C(w)` is faithful for `w ∈ (0, 1)`. -/
theorem symmetricCoinExp_isFaithful {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    IsFaithfulExperiment (symmetricCoinExp w) := by
  intro i
  fin_cases i
  · change IsFaithfulState (diagonal ![(1 - w : ℂ), (w : ℂ)])
    have hd : diagonal ![(1 - w : ℂ), (w : ℂ)] =
        diagonal (fun k : Fin 2 => ((if k = 0 then 1 - w else w : ℝ) : ℂ)) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [hd]
    refine ⟨isPD_diagonal_real fun k => ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, diagonal_apply_eq]
      simp
  · change IsFaithfulState (diagonal ![(w : ℂ), (1 - w : ℂ)])
    have hd : diagonal ![(w : ℂ), (1 - w : ℂ)] =
        diagonal (fun k : Fin 2 => ((if k = 0 then w else 1 - w : ℝ) : ℂ)) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [hd]
    refine ⟨isPD_diagonal_real fun k => ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, diagonal_apply_eq]
      simp

/-- **Channel 1 (`Φ_depol : CPTPMap d d`)**:
    With probability `1 - 2(1 - λ) δ` passes the input through unchanged, and with probability
    `(1 - λ) δ` each prepares `P_0` or `P_1`. Constructed for all `0 < λ < 1` and
    `0 < δ < 1 / (2(1 - λ))`. -/
def depolPostProcessCPTP {d : ℕ} (P : Experiment 2 d) (hP : IsValidExperiment P)
    (δ lam : ℝ) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ_ub : δ < 1 / (2 * (1 - lam))) :
    CPTPMap d d :=
  (CPTPMap.id d).convex3
    (prepareCPTP d (P 0) (hP 0))
    (prepareCPTP d (P 1) (hP 1))
    (c₁ := 1 - 2 * (1 - lam) * δ)
    (c₂ := (1 - lam) * δ)
    (c₃ := (1 - lam) * δ)
    (le_of_lt (one_sub_two_mul_nonneg hlam1 hδ_ub))
    (mul_nonneg (by linarith) (le_of_lt hδ0))
    (mul_nonneg (by linarith) (le_of_lt hδ0))
    (by ring)

/-- `Φ_depol` maps the smoothed depolarized target `U_i = (1 - δ') P_i + δ' Ω` row-wise **exactly**
    onto the unified approximate target `T_i`! -/
theorem depolPostProcessCPTP_apply_smoothedTarget {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ_tr : Matrix.trace Ω = 1)
    (δ lam : ℝ) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ_ub : δ < 1 / (2 * (1 - lam)))
    (i : Fin 2) :
    (depolPostProcessCPTP P hP δ lam hlam1 hδ0 hδ_ub).apply (smoothedTarget P Ω δ lam i) =
      unifiedApproxTarget P Ω δ lam i := by
  have hden_pos : 0 < 1 - 2 * (1 - lam) * δ := one_sub_two_mul_nonneg hlam1 hδ_ub
  have hden_ne : 1 - 2 * (1 - lam) * δ ≠ 0 := ne_of_gt hden_pos
  have htrU : Matrix.trace (smoothedTarget P Ω δ lam i) = 1 := by
    unfold smoothedTarget
    rw [trace_add, trace_smul, trace_smul, (hP i).2, hΩ_tr, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one]
    norm_cast
    ring
  unfold depolPostProcessCPTP
  rw [CPTPMap.convex3_apply, CPTPMap.id_apply, prepareCPTP_apply, prepareCPTP_apply, htrU,
      one_smul, one_smul]
  unfold smoothedTarget unifiedApproxTarget
  have hcoef_dp : (1 - 2 * (1 - lam) * δ) * depolParam δ lam = lam * δ := by
    unfold depolParam
    exact mul_div_cancel₀ _ hden_ne
  have hcoef_1 : (1 - 2 * (1 - lam) * δ) * (1 - depolParam δ lam) + (1 - lam) * δ = 1 - δ := by
    linarith [hcoef_dp]
  fin_cases i
  · ext r c
    simp only [Fin.zero_eta, show (1 : Fin 2) - 0 = 1 from rfl,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast [← hcoef_dp, ← hcoef_1]
    ring
  · ext r c
    simp only [Fin.mk_one, sub_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast [← hcoef_dp, ← hcoef_1]
    ring

theorem exactConvertible_smoothedTarget_unifiedApproxTarget {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ_tr : Matrix.trace Ω = 1)
    (δ lam : ℝ) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ_ub : δ < 1 / (2 * (1 - lam))) :
    ExactConvertible (smoothedTarget P Ω δ lam) (unifiedApproxTarget P Ω δ lam) :=
  ⟨depolPostProcessCPTP P hP δ lam hlam1 hδ0 hδ_ub,
   depolPostProcessCPTP_apply_smoothedTarget P hP Ω hΩ_tr δ lam hlam1 hδ0 hδ_ub⟩

/-- **Channel 2 (`Φ_coin : CPTPMap 2 d`)**:
    Measures the binary classical register in the computational basis and prepares
    `(1 - λ δ) P_b + λ δ Ω` on outcome `b ∈ {0, 1}`. -/
def coinPostProcessCPTP {d : ℕ} (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : IsDensityMatrix Ω)
    (δ lam : ℝ) (hlam0 : 0 < lam) (hδ0 : 0 < δ) (hlamδ : lam * δ < 1) :
    CPTPMap 2 d :=
  let ρ₀ := ((1 - lam * δ : ℝ) : ℂ) • P 0 + ((lam * δ : ℝ) : ℂ) • Ω
  let ρ₁ := ((1 - lam * δ : ℝ) : ℂ) • P 1 + ((lam * δ : ℝ) : ℂ) • Ω
  have h0 : IsDensityMatrix ρ₀ :=
    (hP 0).convex2 (by linarith) (le_of_lt (mul_pos hlam0 hδ0)) (by ring) hΩ
  have h1 : IsDensityMatrix ρ₁ :=
    (hP 1).convex2 (by linarith) (le_of_lt (mul_pos hlam0 hδ0)) (by ring) hΩ
  measureTwoAndPrepareCPTP ρ₀ ρ₁ h0 h1

/-- `Φ_coin` maps the symmetric binary classical coin `C_i` (`w = (1 - λ) δ / (1 - λ δ)`)
    row-wise **exactly** onto the unified approximate target `T_i`! -/
theorem coinPostProcessCPTP_apply_symmetricCoin {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : IsDensityMatrix Ω)
    (δ lam : ℝ) (hlam0 : 0 < lam) (hδ0 : 0 < δ) (hlamδ : lam * δ < 1)
    (i : Fin 2) :
    (coinPostProcessCPTP P hP Ω hΩ δ lam hlam0 hδ0 hlamδ).apply
        (symmetricCoinExp (coinWeight δ lam) i) =
      unifiedApproxTarget P Ω δ lam i := by
  have hden_ne : 1 - lam * δ ≠ 0 := by linarith
  have hw_mul : coinWeight δ lam * (1 - lam * δ) = (1 - lam) * δ := by
    unfold coinWeight
    exact div_mul_cancel₀ _ hden_ne
  have h1w_mul : (1 - coinWeight δ lam) * (1 - lam * δ) = 1 - δ := by
    linarith [hw_mul]
  have hcw : ((coinWeight δ lam : ℂ) * ((1 - lam * δ : ℝ) : ℂ)) = (((1 - lam) * δ : ℝ) : ℂ) := by
    exact_mod_cast hw_mul
  have hc1w : (((1 - coinWeight δ lam : ℝ) : ℂ) * ((1 - lam * δ : ℝ) : ℂ)) =
      ((1 - δ : ℝ) : ℂ) := by
    exact_mod_cast h1w_mul
  have hsum_w : (((1 - coinWeight δ lam : ℝ) : ℂ) * ((lam * δ : ℝ) : ℂ) +
      (coinWeight δ lam : ℂ) * ((lam * δ : ℝ) : ℂ)) = ((lam * δ : ℝ) : ℂ) := by
    have hr : (1 - coinWeight δ lam) * (lam * δ) + coinWeight δ lam * (lam * δ) = lam * δ := by
      ring
    exact_mod_cast hr
  unfold coinPostProcessCPTP
  dsimp only
  rw [measureTwoAndPrepareCPTP_apply]
  unfold symmetricCoinExp unifiedApproxTarget
  fin_cases i
  · ext r c
    simp only [Fin.zero_eta, ↓reduceIte, diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (1 : Fin 2) - 0 = 1 from rfl,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcast1 : (1 : ℂ) - (coinWeight δ lam : ℂ) = ((1 - coinWeight δ lam : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast1]
    have hlhs : ((1 - coinWeight δ lam : ℝ) : ℂ) *
          (((1 - lam * δ : ℝ) : ℂ) * P 0 r c + ((lam * δ : ℝ) : ℂ) * Ω r c) +
        (coinWeight δ lam : ℂ) *
          (((1 - lam * δ : ℝ) : ℂ) * P 1 r c + ((lam * δ : ℝ) : ℂ) * Ω r c) =
        (((1 - coinWeight δ lam : ℝ) : ℂ) * ((1 - lam * δ : ℝ) : ℂ)) * P 0 r c +
        ((coinWeight δ lam : ℂ) * ((1 - lam * δ : ℝ) : ℂ)) * P 1 r c +
        (((1 - coinWeight δ lam : ℝ) : ℂ) * ((lam * δ : ℝ) : ℂ) +
          (coinWeight δ lam : ℂ) * ((lam * δ : ℝ) : ℂ)) * Ω r c := by ring
    rw [hlhs, hc1w, hcw, hsum_w]
  · ext r c
    simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcast1 : (1 : ℂ) - (coinWeight δ lam : ℂ) = ((1 - coinWeight δ lam : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast1]
    have hlhs : (coinWeight δ lam : ℂ) *
          (((1 - lam * δ : ℝ) : ℂ) * P 0 r c + ((lam * δ : ℝ) : ℂ) * Ω r c) +
        ((1 - coinWeight δ lam : ℝ) : ℂ) *
          (((1 - lam * δ : ℝ) : ℂ) * P 1 r c + ((lam * δ : ℝ) : ℂ) * Ω r c) =
        (((1 - coinWeight δ lam : ℝ) : ℂ) * ((1 - lam * δ : ℝ) : ℂ)) * P 1 r c +
        ((coinWeight δ lam : ℂ) * ((1 - lam * δ : ℝ) : ℂ)) * P 0 r c +
        (((1 - coinWeight δ lam : ℝ) : ℂ) * ((lam * δ : ℝ) : ℂ) +
          (coinWeight δ lam : ℂ) * ((lam * δ : ℝ) : ℂ)) * Ω r c := by ring
    rw [hlhs, hc1w, hcw, hsum_w]

theorem exactConvertible_symmetricCoin_unifiedApproxTarget {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : IsDensityMatrix Ω)
    (δ lam : ℝ) (hlam0 : 0 < lam) (hδ0 : 0 < δ) (hlamδ : lam * δ < 1) :
    ExactConvertible (symmetricCoinExp (coinWeight δ lam)) (unifiedApproxTarget P Ω δ lam) :=
  ⟨coinPostProcessCPTP P hP Ω hΩ δ lam hlam0 hδ0 hlamδ,
   coinPostProcessCPTP_apply_symmetricCoin P hP Ω hΩ δ lam hlam0 hδ0 hlamδ⟩

/-! ## 4. Exact Prefactor-Free Effect-Test Variation and Half-Trace-Norm Control -/

/-- Quantum measurement effect `0 ≼ E ≼ I`. -/
def IsQuantumEffect {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPSD E ∧ E ≼ₗ 1

/-- Exact convex-difference decomposition:
    `T_i - P_i = -δ P_i + (1 - λ) δ P_{1 - i} + λ δ Ω = δ (((1 - λ) P_{1 - i} + λ Ω) - P_i)`. -/
lemma unifiedApproxTarget_sub_eq {d : ℕ} (P : Experiment 2 d)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (δ lam : ℝ) (i : Fin 2) :
    unifiedApproxTarget P Ω δ lam i - P i =
      ((-δ : ℝ) : ℂ) • P i +
      (((1 - lam) * δ : ℝ) : ℂ) • P (1 - i) +
      ((lam * δ : ℝ) : ℂ) • Ω := by
  unfold unifiedApproxTarget
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma unifiedApproxTarget_sub_eq_smul_diff {d : ℕ} (P : Experiment 2 d)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (δ lam : ℝ) (i : Fin 2) :
    unifiedApproxTarget P Ω δ lam i - P i =
      (δ : ℂ) • ((((1 - lam : ℝ) : ℂ) • P (1 - i) + (lam : ℂ) • Ω) - P i) := by
  rw [unifiedApproxTarget_sub_eq]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- For any quantum effect `0 ≼ E ≼ I` and density matrix `ρ`, `Tr(E ρ)` is a real number in `[0, 1]`. -/
lemma effect_trace_density_mem_Icc {d : ℕ} {E ρ : Matrix (Fin d) (Fin d) ℂ}
    (hE : IsQuantumEffect E) (hρ : IsDensityMatrix ρ) :
    (Matrix.trace (E * ρ)).im = 0 ∧
      0 ≤ (Matrix.trace (E * ρ)).re ∧ (Matrix.trace (E * ρ)).re ≤ 1 := by
  let R := matSqrt hρ.1
  have hRR : R * Rᴴ = ρ := matSqrt_mul_conjTranspose hρ.1
  have hRH : Rᴴ = R := (matSqrt_isHermitian hρ.1).eq
  have htr_eq : Matrix.trace (E * ρ) = Matrix.trace (R * E * Rᴴ) := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (E * R) Rᴴ, Matrix.mul_assoc]
    rw [hRH]
  have hpsd1 : IsPSD (R * E * Rᴴ) := hE.1.conj R
  have hpsd2 : IsPSD (R * (1 - E) * Rᴴ) := hE.2.conj R
  have hsum : R * E * Rᴴ + R * (1 - E) * Rᴴ = ρ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hRR]
  rw [htr_eq]
  refine ⟨isHermitian_trace_im_zero hpsd1.1, hpsd1.trace_re_nonneg, ?_⟩
  have h2 := hpsd2.trace_re_nonneg
  have htr_sum : (Matrix.trace (R * E * Rᴴ)).re + (Matrix.trace (R * (1 - E) * Rᴴ)).re = 1 := by
    rw [← Complex.add_re, ← trace_add, hsum, hρ.2, Complex.one_re]
  linarith

/-- **Exact Prefactor-Free Effect-Test Variation Bound**:
    For every `i ∈ Fin 2` and every quantum effect `0 ≼ E ≼ I`,
    `‖Tr(E (T_i - P_i))‖ ≤ δ`! -/
theorem unifiedApproxTarget_effect_variation_le {d : ℕ}
    {P : Experiment 2 d} {Ω : Matrix (Fin d) (Fin d) ℂ} {δ lam : ℝ}
    (hP : IsValidExperiment P) (hΩ : IsDensityMatrix Ω)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ)
    (i : Fin 2) {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsQuantumEffect E) :
    ‖Matrix.trace (E * (unifiedApproxTarget P Ω δ lam i - P i))‖ ≤ δ := by
  let Q := ((1 - lam : ℝ) : ℂ) • P (1 - i) + (lam : ℂ) • Ω
  have hQ : IsDensityMatrix Q := (hP (1 - i)).convex2 (by linarith) hlam0 (by ring) hΩ
  have hEQ := effect_trace_density_mem_Icc hE hQ
  have hEP := effect_trace_density_mem_Icc hE (hP i)
  rw [unifiedApproxTarget_sub_eq_smul_diff]
  change ‖Matrix.trace (E * ((δ : ℂ) • (Q - P i)))‖ ≤ δ
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub, smul_eq_mul]
  have hreal_diff : Matrix.trace (E * Q) - Matrix.trace (E * P i) =
      (((Matrix.trace (E * Q)).re - (Matrix.trace (E * P i)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hEQ.1, hEP.1]
  rw [hreal_diff, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg hδ0]
  have habs : |(Matrix.trace (E * Q)).re - (Matrix.trace (E * P i)).re| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hEQ.2.1, hEQ.2.2, hEP.2.1, hEP.2.2]
  nlinarith

/-- Supremum form of the effect-test variation bound:
    `⨆_{0 ≼ E ≼ I} ‖Tr(E (T_i - P_i))‖ ≤ δ`. -/
theorem unifiedApproxTarget_sSup_effect_variation_le {d : ℕ}
    {P : Experiment 2 d} {Ω : Matrix (Fin d) (Fin d) ℂ} {δ lam : ℝ}
    (hP : IsValidExperiment P) (hΩ : IsDensityMatrix Ω)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ) (i : Fin 2) :
    sSup {t : ℝ | ∃ E : Matrix (Fin d) (Fin d) ℂ, IsQuantumEffect E ∧
      t = ‖Matrix.trace (E * (unifiedApproxTarget P Ω δ lam i - P i))‖} ≤ δ := by
  have h0_eff : IsQuantumEffect (0 : Matrix (Fin d) (Fin d) ℂ) :=
    ⟨isPSD_zero d, by simpa [LoewnerLE] using isPSD_one d⟩
  refine csSup_le ⟨0, 0, h0_eff, by simp⟩ ?_
  rintro t ⟨E, hE, rfl⟩
  exact unifiedApproxTarget_effect_variation_le hP hΩ hlam0 hlam1 hδ0 i hE

/-- Spectral half-trace-norm `(1/2) ‖H‖₁ = (1/2) ∑_k |λ_k(H)|` of a Hermitian matrix `H`. -/
def halfTraceNorm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin d, |hH.eigenvalues k|

/-- Helstrom variational identity for zero-trace Hermitian operators: there exists an explicit
    spectral projection `0 ≼ E_+ ≼ I` such that `(1/2) ‖H‖₁ = (Tr(E_+ H)).re ≤ ‖Tr(E_+ H)‖`. -/
lemma exists_effect_attaining_halfTraceNorm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (htr : Matrix.trace H = 0) :
    ∃ E : Matrix (Fin d) (Fin d) ℂ, IsQuantumEffect E ∧
      halfTraceNorm hH = (Matrix.trace (E * H)).re := by
  let fpos : ℝ → ℝ := fun x => if 0 ≤ x then 1 else 0
  let E := hermFuncCalc hH fpos
  have hE_psd : IsPSD E := hermFuncCalc_isPSD hH fun i => by
    dsimp [fpos]; split_ifs <;> norm_num
  have hE_le1 : E ≼ₗ 1 := by
    rw [LoewnerLE, ← hermFuncCalc_const_one hH]
    have hsub : hermFuncCalc hH (fun _ => 1) - hermFuncCalc hH fpos =
        hermFuncCalc hH (fun x => 1 - fpos x) := by
      unfold hermFuncCalc
      dsimp only
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      simp only [Matrix.sub_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij]
    rw [hsub]
    exact hermFuncCalc_isPSD hH fun i => by
      dsimp [fpos]; split_ifs <;> norm_num
  refine ⟨E, ⟨hE_psd, hE_le1⟩, ?_⟩
  have hEH : E * H = hermFuncCalc hH (fun x => fpos x * x) := by
    conv_lhs => rw [← hermFuncCalc_id hH]
    rw [hermFuncCalc_mul]
    rfl
  rw [hEH, hermFuncCalc_trace, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hsum_zero : ∑ k : Fin d, hH.eigenvalues k = 0 := by
    have h1 := congrArg Complex.re (hermFuncCalc_trace hH id)
    rw [hermFuncCalc_id, htr, Complex.zero_re, Complex.re_sum] at h1
    simpa using h1.symm
  unfold halfTraceNorm
  have hpt : ∀ x : ℝ, |x| = 2 * (fpos x * x) - x := by
    intro x
    dsimp [fpos]
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]; ring
    · have hlt : x < 0 := not_le.mp hx
      simp [hx, abs_of_neg hlt]
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, sub_zero]
  ring

/-- **Exact Spectral Half-Trace-Norm Bound `(1/2) ‖T_i - P_i‖₁ ≤ δ` (Zero Polynomial Prefactors)**: -/
theorem unifiedApproxTarget_halfTraceNorm_le {d : ℕ}
    {P : Experiment 2 d} {Ω : Matrix (Fin d) (Fin d) ℂ} {δ lam : ℝ}
    (hP : IsValidExperiment P) (hΩ : IsDensityMatrix Ω)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i : Fin 2) :
    let hT := unifiedApproxTarget_isValid hP hΩ hlam0 hlam1 hδ0 hδ1 i
    halfTraceNorm (hT.1.1.sub (hP i).1.1) ≤ δ := by
  intro hT
  have htr : Matrix.trace (unifiedApproxTarget P Ω δ lam i - P i) = 0 := by
    rw [trace_sub, hT.2, (hP i).2, sub_self]
  obtain ⟨E, hE, heq⟩ := exists_effect_attaining_halfTraceNorm (hT.1.1.sub (hP i).1.1) htr
  rw [heq]
  exact le_trans (Complex.re_le_norm _)
    (unifiedApproxTarget_effect_variation_le hP hΩ hlam0 hlam1 hδ0 i hE)

/-! ## 5. Dual Data-Processing Monotone Bounds & Classical Log-Likelihood Ratio Bound -/

/-- Simultaneous dual post-processing upper bounds `D_φ(T) ≤ D_φ(U)` and `D_φ(T) ≤ D_φ(C)`
    for every functional `D_φ` satisfying CPTP data-processing monotonicity
    (`ExactConvertible A B → D_φ B ≤ D_φ A`). -/
theorem dual_postProcessing_divergence_bounds {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : IsDensityMatrix Ω)
    (δ lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ_ub : δ < 1 / (2 * (1 - lam))) (hlamδ : lam * δ < 1)
    (D_phi : ∀ {k : ℕ}, Experiment 2 k → ℝ)
    (h_mono : ∀ {k₁ k₂ : ℕ} {A : Experiment 2 k₁} {B : Experiment 2 k₂},
      ExactConvertible A B → D_phi B ≤ D_phi A) :
    D_phi (unifiedApproxTarget P Ω δ lam) ≤ D_phi (smoothedTarget P Ω δ lam) ∧
    D_phi (unifiedApproxTarget P Ω δ lam) ≤ D_phi (symmetricCoinExp (coinWeight δ lam)) :=
  ⟨h_mono (exactConvertible_smoothedTarget_unifiedApproxTarget P hP Ω hΩ.2 δ lam hlam1 hδ0 hδ_ub),
   h_mono (exactConvertible_symmetricCoin_unifiedApproxTarget P hP Ω hΩ δ lam hlam0 hδ0 hlamδ)⟩

/-- Classical binary log-likelihood ratio bound:
    `log((1 - w) / w) ≤ -log δ - log(1 - λ)` whenever `0 < λ < 1` and `0 < δ < 1`. -/
theorem coinWeight_log_likelihood_le {δ lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log ((1 - coinWeight δ lam) / coinWeight δ lam) ≤
      -Real.log δ - Real.log (1 - lam) := by
  have h1lam : 0 < 1 - lam := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hden : 0 < 1 - lam * δ := by nlinarith
  have hratio : (1 - coinWeight δ lam) / coinWeight δ lam =
      (1 - δ) / ((1 - lam) * δ) := by
    unfold coinWeight
    have hden_ne : 1 - lam * δ ≠ 0 := ne_of_gt hden
    have ha_ne : (1 - lam) * δ ≠ 0 := ne_of_gt (mul_pos h1lam hδ0)
    field_simp [hden_ne, ha_ne]
    ring
  rw [hratio]
  have hpos_lhs : 0 < (1 - δ) / ((1 - lam) * δ) :=
    div_pos h1δ (mul_pos h1lam hδ0)
  have hle : (1 - δ) / ((1 - lam) * δ) ≤ 1 / ((1 - lam) * δ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos h1lam hδ0))
    linarith
  calc
    Real.log ((1 - δ) / ((1 - lam) * δ))
      ≤ Real.log (1 / ((1 - lam) * δ)) := Real.log_le_log hpos_lhs hle
    _ = -Real.log ((1 - lam) * δ) := by rw [one_div, Real.log_inv]
    _ = -Real.log δ - Real.log (1 - lam) := by
      rw [Real.log_mul (ne_of_gt h1lam) (ne_of_gt hδ0)]
      ring

/-! ## 6. Half-Order `s → 1/2` Two-Term Retention `-2 log 2` Escape Theorem -/

/-- Order-`s` symmetric binary Petz/Chernoff reading `(1 - w)^s w^{1 - s} + w^s (1 - w)^{1 - s}`. -/
def symBinaryReading (s w : ℝ) : ℝ :=
  (1 - w) ^ s * w ^ (1 - s) + w ^ s * (1 - w) ^ (1 - s)

/-- Order-`s` Rényi divergence of the symmetric binary coin `(C_0, C_1)`:
    `D_s(C(w)) = -(1 / (1 - s)) * log((1 - w)^s w^{1 - s} + w^s (1 - w)^{1 - s})`. -/
def symBinaryDivergence (s w : ℝ) : ℝ :=
  -(1 / (1 - s)) * Real.log (symBinaryReading s w)

/-- **Exact Two-Term Symmetric Binary Factorization Identity**:
    For all `w ∈ (0, 1)` and `s ∈ ℝ` (`q = 1 - s`),
    `(1 - w)^s w^q + w^s (1 - w)^q = (1 - w)^s w^q (1 + (w / (1 - w))^{2(s - 1/2)})`. -/
theorem symBinaryReading_eq_factor {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (s : ℝ) :
    symBinaryReading s w =
      (1 - w) ^ s * w ^ (1 - s) * (1 + (w / (1 - w)) ^ (2 * (s - 1 / 2))) := by
  have h1w : 0 < 1 - w := by linarith
  unfold symBinaryReading
  rw [mul_add, mul_one]
  congr 1
  rw [Real.div_rpow (le_of_lt hw0) (le_of_lt h1w)]
  have h1 : (1 - w) ^ s * w ^ (1 - s) * (w ^ (2 * (s - 1 / 2)) / (1 - w) ^ (2 * (s - 1 / 2))) =
      (w ^ (1 - s) * w ^ (2 * (s - 1 / 2))) *
        ((1 - w) ^ s / (1 - w) ^ (2 * (s - 1 / 2))) := by
    ring
  rw [h1, ← Real.rpow_add hw0, ← Real.rpow_sub h1w]
  have he1 : 1 - s + 2 * (s - 1 / 2) = s := by ring
  have he2 : s - 2 * (s - 1 / 2) = 1 - s := by ring
  rw [he1, he2]

/-- Two-term lower bound for `s ∈ [1/2, 1)` and `w ∈ (0, 1)`:
    `(1 - w)^s w^q + w^s (1 - w)^q ≥ (1 - w) w^q (1 + (w / (1 - w))^{2(s - 1/2)})`. -/
theorem symBinaryReading_ge_one_sub_mul {w s : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hs_lt1 : s ≤ 1) :
    (1 - w) * w ^ (1 - s) * (1 + (w / (1 - w)) ^ (2 * (s - 1 / 2))) ≤
      symBinaryReading s w := by
  have h1w : 0 < 1 - w := by linarith
  have h1w_le1 : 1 - w ≤ 1 := by linarith
  rw [symBinaryReading_eq_factor hw0 hw1 s]
  have hrpow : 1 - w ≤ (1 - w) ^ s := by
    conv_lhs => rw [← Real.rpow_one (1 - w)]
    exact Real.rpow_le_rpow_of_exponent_ge h1w h1w_le1 hs_lt1
  have hpos1 : 0 ≤ w ^ (1 - s) := Real.rpow_nonneg (le_of_lt hw0) _
  have hpos2 : 0 ≤ 1 + (w / (1 - w)) ^ (2 * (s - 1 / 2)) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg (le_of_lt hw0) (le_of_lt h1w)) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow hpos1) hpos2

/-- Exact substituted coin-weight reading formula for `w = (1 - λ) δ / (1 - λ δ)` and
    uniform `(1 - λ)^{1/2}` lower bound across `s ∈ [1/2, 1)`. -/
theorem symBinaryReading_coinWeight_eq_and_lower_bound {δ lam s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs_ge : 1 / 2 ≤ s) (hs_lt : s < 1) :
    let w := coinWeight δ lam
    symBinaryReading s w =
      ((1 - δ) ^ s * (1 - lam) ^ (1 - s) / (1 - lam * δ)) * δ ^ (1 - s) *
        (1 + ((1 - lam) * δ / (1 - δ)) ^ (2 * (s - 1 / 2))) ∧
    (1 - δ) * (1 - lam) ^ (1 / 2 : ℝ) * δ ^ (1 - s) *
        (1 + ((1 - lam) * δ) ^ (2 * (s - 1 / 2))) ≤ symBinaryReading s w := by
  intro w
  have h1lam : 0 < 1 - lam := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hden : 0 < 1 - lam * δ := by nlinarith
  have hw0 : 0 < w := div_pos (mul_pos h1lam hδ0) hden
  have hw1 : w < 1 := by
    change ((1 - lam) * δ) / (1 - lam * δ) < 1
    rw [div_lt_one hden]
    linarith
  have h1w_eq : 1 - w = (1 - δ) / (1 - lam * δ) := by
    change 1 - ((1 - lam) * δ) / (1 - lam * δ) = (1 - δ) / (1 - lam * δ)
    have hne : 1 - lam * δ ≠ 0 := ne_of_gt hden
    field_simp [hne]
    ring
  have hratio_eq : w / (1 - w) = (1 - lam) * δ / (1 - δ) := by
    rw [h1w_eq]
    change (((1 - lam) * δ) / (1 - lam * δ)) / ((1 - δ) / (1 - lam * δ)) =
      (1 - lam) * δ / (1 - δ)
    have hne : 1 - lam * δ ≠ 0 := ne_of_gt hden
    have h1δ_ne : 1 - δ ≠ 0 := ne_of_gt h1δ
    field_simp [hne, h1δ_ne]
  have hid : symBinaryReading s w =
      ((1 - δ) ^ s * (1 - lam) ^ (1 - s) / (1 - lam * δ)) * δ ^ (1 - s) *
        (1 + ((1 - lam) * δ / (1 - δ)) ^ (2 * (s - 1 / 2))) := by
    rw [symBinaryReading_eq_factor hw0 hw1 s, hratio_eq, h1w_eq]
    change ((1 - δ) / (1 - lam * δ)) ^ s * (((1 - lam) * δ) / (1 - lam * δ)) ^ (1 - s) *
        (1 + ((1 - lam) * δ / (1 - δ)) ^ (2 * (s - 1 / 2))) = _
    rw [Real.div_rpow (le_of_lt h1δ) (le_of_lt hden),
        Real.div_rpow (le_of_lt (mul_pos h1lam hδ0)) (le_of_lt hden),
        Real.mul_rpow (le_of_lt h1lam) (le_of_lt hδ0)]
    have hden_sum : (1 - lam * δ) ^ s * (1 - lam * δ) ^ (1 - s) = 1 - lam * δ := by
      rw [← Real.rpow_add hden]
      have hs1 : s + (1 - s) = 1 := by ring
      rw [hs1, Real.rpow_one]
    have hden_s_ne : (1 - lam * δ) ^ s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hden _)
    have hden_q_ne : (1 - lam * δ) ^ (1 - s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hden _)
    have hden_ne : 1 - lam * δ ≠ 0 := ne_of_gt hden
    field_simp [hden_s_ne, hden_q_ne, hden_ne]
    have hden_sum' : (1 - δ * lam) ^ s * (1 - δ * lam) ^ (1 - s) = 1 - δ * lam := by
      simpa [mul_comm] using hden_sum
    rw [hden_sum']
  refine ⟨hid, ?_⟩
  rw [hid]
  have hb1 : 1 - δ ≤ (1 - δ) ^ s := by
    conv_lhs => rw [← Real.rpow_one (1 - δ)]
    exact Real.rpow_le_rpow_of_exponent_ge h1δ (by linarith) (le_of_lt hs_lt)
  have hb2 : (1 - lam) ^ (1 / 2 : ℝ) ≤ (1 - lam) ^ (1 - s) :=
    Real.rpow_le_rpow_of_exponent_ge h1lam (by linarith) (by linarith)
  have hb3 : (1 - δ) * (1 - lam) ^ (1 / 2 : ℝ) ≤
      (1 - δ) ^ s * (1 - lam) ^ (1 - s) / (1 - lam * δ) := by
    have hmul : (1 - δ) * (1 - lam) ^ (1 / 2 : ℝ) ≤ (1 - δ) ^ s * (1 - lam) ^ (1 - s) :=
      mul_le_mul hb1 hb2 (Real.rpow_nonneg (le_of_lt h1lam) _)
        (Real.rpow_nonneg (le_of_lt h1δ) _)
    have hdiv : (1 - δ) ^ s * (1 - lam) ^ (1 - s) ≤
        (1 - δ) ^ s * (1 - lam) ^ (1 - s) / (1 - lam * δ) := by
      have hnum_nn : 0 ≤ (1 - δ) ^ s * (1 - lam) ^ (1 - s) :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt h1δ) _) (Real.rpow_nonneg (le_of_lt h1lam) _)
      have hlamδ_pos : 0 < lam * δ := mul_pos hlam0 hδ0
      rw [le_div_iff₀ hden]
      nlinarith
    exact le_trans hmul hdiv
  have hb4 : 1 + ((1 - lam) * δ) ^ (2 * (s - 1 / 2)) ≤
      1 + ((1 - lam) * δ / (1 - δ)) ^ (2 * (s - 1 / 2)) := by
    have hpow_le : ((1 - lam) * δ) ^ (2 * (s - 1 / 2)) ≤
        ((1 - lam) * δ / (1 - δ)) ^ (2 * (s - 1 / 2)) := by
      apply Real.rpow_le_rpow (le_of_lt (mul_pos h1lam hδ0)) _ (by linarith)
      rw [le_div_iff₀ h1δ]
      nlinarith [mul_pos h1lam hδ0]
    linarith
  have hpos_δq : 0 ≤ δ ^ (1 - s) := Real.rpow_nonneg (le_of_lt hδ0) _
  have hpos_br : 0 ≤ 1 + ((1 - lam) * δ) ^ (2 * (s - 1 / 2)) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (le_of_lt (mul_pos h1lam hδ0)) _)
  have hpos_lhs : 0 ≤ (1 - δ) ^ s * (1 - lam) ^ (1 - s) / (1 - lam * δ) * δ ^ (1 - s) :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt h1δ) _)
      (Real.rpow_nonneg (le_of_lt h1lam) _)) (le_of_lt hden)) hpos_δq
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb3 hpos_δq) hb4 hpos_br hpos_lhs

/-- Helper limit: `n * (s_n - 1/2) → 0` implies `s_n → 1/2`. -/
lemma tendsto_half_of_mul_sub_tendsto_zero {s : ℕ → ℝ}
    (hns : Tendsto (fun n : ℕ => (n : ℝ) * (s n - 1 / 2)) atTop (nhds 0)) :
    Tendsto s atTop (nhds (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hprod : Tendsto (fun n : ℕ => ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * (s n - 1 / 2)))
      atTop (nhds (0 * 0)) := hinv.mul hns
  rw [mul_zero] at hprod
  have hsub : Tendsto (fun n : ℕ => s n - 1 / 2) atTop (nhds 0) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  have hadd := hsub.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  simpa using hadd

/-- **Half-Order `s_n → 1/2` Two-Term Retention `-2 log 2` Asymptotic Escape Theorem**:
    With `δ_n = e^{-n β}` (`β > 0`), `λ_n = 1 / (n + 1)`, and `w_n = coinWeight δ_n λ_n`,
    whenever `s_n ∈ [1/2, 1)` eventually and `n (s_n - 1/2) → 0` as `n → ∞`:
    1. The scaled two-term symmetric binary reading converges to `2`:
       `symBinaryReading (s n) w_n / exp(-(1 - s n) n β) → 2`;
    2. The symmetric binary Rényi divergence exhibits an exact `-2 log 2` asymptotic drop:
       `symBinaryDivergence (s n) w_n - (n β - 2 log 2) → 0`;
    3. For every `ε > 0`, eventually `symBinaryDivergence (s n) w_n ≤ n β - 2 log 2 + ε`. -/
theorem half_order_two_term_escape_asymptotics {β : ℝ} (hβ : 0 < β)
    {s : ℕ → ℝ}
    (hs_range : ∀ᶠ n : ℕ in atTop, s n ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hns : Tendsto (fun n : ℕ => (n : ℝ) * (s n - 1 / 2)) atTop (nhds 0)) :
    let δ : ℕ → ℝ := fun n => Real.exp (-(n : ℝ) * β)
    let lam : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let w : ℕ → ℝ := fun n => coinWeight (δ n) (lam n)
    Tendsto (fun n : ℕ =>
        symBinaryReading (s n) (w n) / Real.exp (-(1 - s n) * (n : ℝ) * β))
      atTop (nhds 2) ∧
    Tendsto (fun n : ℕ =>
        symBinaryDivergence (s n) (w n) - ((n : ℝ) * β - 2 * Real.log 2))
      atTop (nhds 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        symBinaryDivergence (s n) (w n) ≤ (n : ℝ) * β - 2 * Real.log 2 + ε) := by
  intro δ lam w
  have hs_lim : Tendsto s atTop (nhds (1 / 2 : ℝ)) :=
    tendsto_half_of_mul_sub_tendsto_zero hns
  have hq_lim : Tendsto (fun n : ℕ => 1 - s n) atTop (nhds (1 / 2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim
    norm_num at h
    exact h
  have hδ_lim : Tendsto δ atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ => (n : ℝ) * β) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hβ tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => -((n : ℝ) * β)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hlin
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * β))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa [δ, neg_mul] using hexp
  have hlam_lim : Tendsto lam atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1δ_lim : Tendsto (fun n : ℕ => 1 - δ n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim
  have h1lam_lim : Tendsto (fun n : ℕ => 1 - lam n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlam_lim
  have hden_lim : Tendsto (fun n : ℕ => 1 - lam n * δ n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlam_lim.mul hδ_lim)
  have hpow1 : Tendsto (fun n : ℕ => (1 - δ n) ^ (s n)) atTop (nhds 1) := by
    have h := h1δ_lim.rpow hs_lim (Or.inl one_ne_zero)
    simpa using h
  have hpow2 : Tendsto (fun n : ℕ => (1 - lam n) ^ (1 - s n)) atTop (nhds 1) := by
    have h := h1lam_lim.rpow hq_lim (Or.inl one_ne_zero)
    simpa using h
  have hfront_lim : Tendsto (fun n : ℕ =>
      (1 - δ n) ^ (s n) * (1 - lam n) ^ (1 - s n) / (1 - lam n * δ n)) atTop (nhds 1) := by
    have hmul12 : Tendsto (fun n : ℕ => (1 - δ n) ^ (s n) * (1 - lam n) ^ (1 - s n))
        atTop (nhds (1 * 1)) := Tendsto.mul hpow1 hpow2
    rw [mul_one] at hmul12
    have hdiv12 : Tendsto (fun n : ℕ =>
        ((1 - δ n) ^ (s n) * (1 - lam n) ^ (1 - s n)) / (1 - lam n * δ n))
        atTop (nhds (1 / 1)) := Tendsto.div hmul12 hden_lim one_ne_zero
    simpa using hdiv12
  -- Exponent of the second retained term tends to 0:
  have hexp_arg : Tendsto (fun n : ℕ =>
      2 * (s n - 1 / 2) * (Real.log (1 - lam n) - Real.log (1 - δ n)) -
        2 * β * ((n : ℝ) * (s n - 1 / 2))) atTop (nhds 0) := by
    have hsub_s : Tendsto (fun n : ℕ => 2 * (s n - 1 / 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => s n - 1 / 2) atTop (nhds 0) := by
        simpa using hs_lim.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    have hlog1 : Tendsto (fun n : ℕ => Real.log (1 - lam n)) atTop (nhds 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp h1lam_lim
      simpa [Function.comp_def] using hc
    have hlog2 : Tendsto (fun n : ℕ => Real.log (1 - δ n)) atTop (nhds 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp h1δ_lim
      simpa [Function.comp_def] using hc
    have ht1 : Tendsto (fun n : ℕ =>
        2 * (s n - 1 / 2) * (Real.log (1 - lam n) - Real.log (1 - δ n))) atTop (nhds 0) := by
      simpa using hsub_s.mul (hlog1.sub hlog2)
    have ht2 : Tendsto (fun n : ℕ => 2 * β * ((n : ℝ) * (s n - 1 / 2))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * β)).mul hns
    simpa using ht1.sub ht2
  have hsecond_lim : Tendsto (fun n : ℕ =>
      1 + ((1 - lam n) * δ n / (1 - δ n)) ^ (2 * (s n - 1 / 2))) atTop (nhds 2) := by
    have hev : (fun n : ℕ =>
        1 + Real.exp (2 * (s n - 1 / 2) * (Real.log (1 - lam n) - Real.log (1 - δ n)) -
          2 * β * ((n : ℝ) * (s n - 1 / 2)))) =ᶠ[atTop]
        (fun n : ℕ => 1 + ((1 - lam n) * δ n / (1 - δ n)) ^ (2 * (s n - 1 / 2))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlam0 : 0 < lam n := by dsimp [lam]; positivity
      have hlam1 : lam n < 1 := by
        dsimp [lam]
        rw [div_lt_one (by linarith)]
        linarith
      have h1lam : 0 < 1 - lam n := by linarith
      have hδ0 : 0 < δ n := Real.exp_pos _
      have hδ1 : δ n < 1 := by
        dsimp [δ]
        rw [Real.exp_lt_one_iff]
        have hm : 0 < (n : ℝ) * β := mul_pos hn_pos hβ
        linarith
      have h1δ : 0 < 1 - δ n := by linarith
      have hbase : 0 < (1 - lam n) * δ n / (1 - δ n) :=
        div_pos (mul_pos h1lam hδ0) h1δ
      rw [Real.rpow_def_of_pos hbase]
      congr 2
      rw [Real.log_div (ne_of_gt (mul_pos h1lam hδ0)) (ne_of_gt h1δ),
          Real.log_mul (ne_of_gt h1lam) (ne_of_gt hδ0)]
      dsimp [δ]
      rw [Real.log_exp]
      ring
    have hexp_lim : Tendsto (fun n : ℕ =>
        1 + Real.exp (2 * (s n - 1 / 2) * (Real.log (1 - lam n) - Real.log (1 - δ n)) -
          2 * β * ((n : ℝ) * (s n - 1 / 2)))) atTop (nhds 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg)
      norm_num at h
      exact h
    exact hexp_lim.congr' hev
  -- 1. Scaled reading ratio tends to 2:
  have hratio_lim : Tendsto (fun n : ℕ =>
      symBinaryReading (s n) (w n) / Real.exp (-(1 - s n) * (n : ℝ) * β))
      atTop (nhds 2) := by
    have hprod_lim : Tendsto (fun n : ℕ =>
        ((1 - δ n) ^ (s n) * (1 - lam n) ^ (1 - s n) / (1 - lam n * δ n)) *
        (1 + ((1 - lam n) * δ n / (1 - δ n)) ^ (2 * (s n - 1 / 2)))) atTop (nhds 2) := by
      have h := hfront_lim.mul hsecond_lim
      norm_num at h
      exact h
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hs_range] with n hn hs
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam0 : 0 < lam n := by dsimp [lam]; positivity
    have hlam1 : lam n < 1 := by
      dsimp [lam]; rw [div_lt_one (by linarith)]; linarith
    have hδ0 : 0 < δ n := Real.exp_pos _
    have hδ1 : δ n < 1 := by
      dsimp [δ]; rw [Real.exp_lt_one_iff]
      have hm : 0 < (n : ℝ) * β := mul_pos hn_pos hβ
      linarith
    have hid := (symBinaryReading_coinWeight_eq_and_lower_bound
      hlam0 hlam1 hδ0 hδ1 hs.1 hs.2).1
    change _ = symBinaryReading (s n) (w n) / Real.exp (-(1 - s n) * (n : ℝ) * β)
    rw [show w n = coinWeight (δ n) (lam n) from rfl, hid]
    have hδpow : (δ n) ^ (1 - s n) = Real.exp (-(1 - s n) * (n : ℝ) * β) := by
      dsimp [δ]
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [hδpow]
    have hexp_ne : Real.exp (-(1 - s n) * (n : ℝ) * β) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hexp_ne]
  -- 2. Divergence difference tends to 0:
  have hdiv_lim : Tendsto (fun n : ℕ =>
      symBinaryDivergence (s n) (w n) - ((n : ℝ) * β - 2 * Real.log 2))
      atTop (nhds 0) := by
    let R : ℕ → ℝ := fun n =>
      symBinaryReading (s n) (w n) / Real.exp (-(1 - s n) * (n : ℝ) * β)
    have hlogR : Tendsto (fun n : ℕ => Real.log (R n) / (1 - s n))
        atTop (nhds (2 * Real.log 2)) := by
      have hl : Tendsto (fun n : ℕ => Real.log (R n)) atTop (nhds (Real.log 2)) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp hratio_lim
      have hd := hl.div hq_lim (by norm_num)
      have heq : Real.log 2 / (1 / 2 : ℝ) = 2 * Real.log 2 := by ring
      rwa [heq] at hd
    have hdiff0 : Tendsto (fun n : ℕ => 2 * Real.log 2 - Real.log (R n) / (1 - s n))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * Real.log 2)).sub hlogR
    refine hdiff0.congr' ?_
    have hR_pos : ∀ᶠ n : ℕ in atTop, 0 < R n :=
      hratio_lim.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hR_pos, hs_range] with n hRn hs
    have hq_ne : 1 - s n ≠ 0 := by linarith [hs.2]
    have hexp_pos : 0 < Real.exp (-(1 - s n) * (n : ℝ) * β) := Real.exp_pos _
    have hread_eq : symBinaryReading (s n) (w n) =
        R n * Real.exp (-(1 - s n) * (n : ℝ) * β) := by
      dsimp [R]
      exact (div_mul_cancel₀ _ (ne_of_gt hexp_pos)).symm
    unfold symBinaryDivergence
    rw [hread_eq, Real.log_mul (ne_of_gt hRn) (ne_of_gt hexp_pos), Real.log_exp]
    field_simp [hq_ne]
    ring
  -- 3. Eventual upper bound `≤ n β - 2 log 2 + ε` for every `ε > 0`:
  refine ⟨hratio_lim, hdiv_lim, fun ε hε => ?_⟩
  filter_upwards [hdiv_lim.eventually (gt_mem_nhds hε)] with n hn
  linarith

end ExpErrorSpectralKernel
