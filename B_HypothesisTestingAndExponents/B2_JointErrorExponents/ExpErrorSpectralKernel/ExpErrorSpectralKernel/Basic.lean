module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unified Quantum Statistical Experiment & CPTP Foundation (`ExpErrorSpectralKernel/Basic.lean`)

This module establishes the single source of truth (SSOT) for all three pillars of the
Quantum Forward Unified Theory formalization:
1. Hermitian, Positive Semidefinite (`IsPSD`), Strictly Positive Definite (`IsPD`),
   and trace-one Density Matrices (`IsDensityMatrix`, `IsFaithfulState`) on `Matrix (Fin d) (Fin d) ℂ`;
2. Finite-Kraus Completely Positive Trace-Preserving quantum channels (`CPTPMap d₁ d₂`)
   and Positive Trace-Preserving maps (`PTPMap d₁ d₂`), proving preservation of Hermiticity,
   positivity, and trace, plus closure under composition and Kronecker tensor products;
3. `h`-hypothesis quantum statistical experiments (`Experiment h d`), exact common-channel
   convertibility (`ExactConvertible`), independent-return catalytic convertibility
   (`CatalyticConvertibleWith`, `CatalyticConvertible`), and universal asymptotic rate
   obstruction theorems for `n → m` tensor-power conversions.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExpErrorSpectralKernel

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Quadratic Forms, Positivity, and Quantum States -/

/-- Hermitian quadratic form `vᴴ ρ v = ∑ i j, conj (v i) * ρ i j * v j`. -/
def vecQuad {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : ℂ :=
  star v ⬝ᵥ (ρ *ᵥ v)

lemma vecQuad_zero {d : ℕ} (v : Fin d → ℂ) :
    vecQuad (0 : Matrix (Fin d) (Fin d) ℂ) v = 0 := by
  simp [vecQuad]

lemma vecQuad_vec_zero {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    vecQuad ρ 0 = 0 := by
  simp [vecQuad]

lemma vecQuad_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    vecQuad (A + B) v = vecQuad A v + vecQuad B v := by
  simp [vecQuad, add_mulVec, dotProduct_add]

lemma vecQuad_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    vecQuad (A - B) v = vecQuad A v - vecQuad B v := by
  simp [vecQuad, sub_mulVec, dotProduct_sub]

lemma vecQuad_smul_real {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (vecQuad ((c : ℂ) • A) v).re = c * (vecQuad A v).re := by
  have h : vecQuad ((c : ℂ) • A) v = (c : ℂ) * vecQuad A v := by
    unfold vecQuad
    simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (∑ j : Fin d, (c : ℂ) * A i j * v j) =
        (c : ℂ) * (∑ j : Fin d, A i j * v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hi]
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma vecQuad_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    vecQuad (∑ i ∈ s, f i) v = ∑ i ∈ s, vecQuad (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecQuad_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, vecQuad_add, ih, Finset.sum_insert ha]

/-- Pullback identity for congruence: `vᴴ (M ρ Mᴴ) v = (Mᴴ v)ᴴ ρ (Mᴴ v)`. -/
lemma vecQuad_conj {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℂ)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) (v : Fin d₂ → ℂ) :
    vecQuad (M * ρ * Mᴴ) v = vecQuad ρ (Mᴴ *ᵥ v) := by
  have hstar : star v ᵥ* M = star (Mᴴ *ᵥ v) := by
    ext j
    simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [vecQuad, Matrix.mul_assoc, ← mulVec_mulVec]
  rw [dotProduct_mulVec, hstar]

lemma vecQuad_one_re {d : ℕ} (v : Fin d → ℂ) :
    (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) v).re = ∑ i : Fin d, Complex.normSq (v i) := by
  simp only [vecQuad, one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj]
  exact Complex.ofReal_re _

lemma vecQuad_stdBasis {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    vecQuad ρ (Pi.single i 1) = ρ i i := by
  simp only [vecQuad, mulVec, dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, star_one, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Positive semidefinite matrix: Hermitian with nonnegative quadratic form on `ℂ^d`. -/
def IsPSD {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (vecQuad ρ v).re

/-- Strictly positive definite matrix: Hermitian with strictly positive quadratic form on nonzero vectors. -/
def IsPD {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ v : Fin d → ℂ, v ≠ 0 → 0 < (vecQuad ρ v).re

/-- Loewner partial order `A ≼ₗ B` defined as `IsPSD (B - A)`. -/
def LoewnerLE {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPSD (B - A)

infix:50 " ≼ₗ " => LoewnerLE

/-- Physical quantum state (density matrix): positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPSD ρ ∧ Matrix.trace ρ = 1

/-- Faithful (full-rank) physical quantum state: strictly positive definite with unit trace. -/
def IsFaithfulState {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPD ρ ∧ Matrix.trace ρ = 1

lemma IsPD.isPSD {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : IsPD ρ) : IsPSD ρ := by
  refine ⟨h.1, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [vecQuad_vec_zero]
  · exact le_of_lt (h.2 v hv)

lemma IsFaithfulState.isDensityMatrix {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (h : IsFaithfulState ρ) : IsDensityMatrix ρ :=
  ⟨h.1.isPSD, h.2⟩

lemma isPSD_zero (d : ℕ) : IsPSD (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨isHermitian_zero, fun v => by simp [vecQuad_zero]⟩

lemma isPD_one (d : ℕ) : IsPD (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨isHermitian_one, fun v hv => ?_⟩
  rw [vecQuad_one_re]
  have ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

lemma isPSD_one (d : ℕ) : IsPSD (1 : Matrix (Fin d) (Fin d) ℂ) :=
  (isPD_one d).isPSD

lemma IsPSD.add {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) : IsPSD (A + B) := by
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  rw [vecQuad_add, Complex.add_re]
  exact add_nonneg (hA.2 v) (hB.2 v)

lemma IsPSD.smul_real {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) : IsPSD ((c : ℂ) • A) := by
  refine ⟨?_, fun v => ?_⟩
  · simp only [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [vecQuad_smul_real]
    exact mul_nonneg hc (hA.2 v)

lemma isPSD_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ)
    (hf : ∀ i ∈ s, IsPSD (f i)) : IsPSD (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPSD_zero d
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma IsPSD.conj {d₁ d₂ : ℕ} {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : IsPSD ρ)
    (M : Matrix (Fin d₂) (Fin d₁) ℂ) : IsPSD (M * ρ * Mᴴ) := by
  refine ⟨?_, fun v => ?_⟩
  · simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, hρ.1.eq]
  · rw [vecQuad_conj]
    exact hρ.2 (Mᴴ *ᵥ v)

lemma isPSD_mul_conjTranspose {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℂ) :
    IsPSD (M * Mᴴ) := by
  simpa using (isPSD_one d₁).conj M

lemma isPSD_conjTranspose_mul {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℂ) :
    IsPSD (Mᴴ * M) := by
  have h := isPSD_mul_conjTranspose Mᴴ
  simpa using h

lemma IsPSD.diag_re_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) (i : Fin d) : 0 ≤ (ρ i i).re := by
  have h := hρ.2 (Pi.single i 1)
  rwa [vecQuad_stdBasis] at h

lemma isHermitian_diag_im_zero {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (i : Fin d) : (ρ i i).im = 0 := by
  have h := congrFun (congrFun hρ.eq i) i
  simp only [conjTranspose_apply, RCLike.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

lemma isHermitian_trace_im_zero {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) : (Matrix.trace ρ).im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  exact Finset.sum_eq_zero (fun i _ => isHermitian_diag_im_zero hρ i)

lemma IsPSD.trace_re_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) : 0 ≤ (Matrix.trace ρ).re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => hρ.diag_re_nonneg i)

lemma IsPD.trace_re_pos {d : ℕ} (hd : 0 < d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPD ρ) : 0 < (Matrix.trace ρ).re := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hne : (Pi.single i₀ (1 : ℂ) : Fin d → ℂ) ≠ 0 := by
    intro h
    have h1 := congrFun h i₀
    simp [i₀] at h1
  have hi₀ : 0 < (ρ i₀ i₀).re := by
    have h := hρ.2 (Pi.single i₀ 1) hne
    rwa [vecQuad_stdBasis] at h
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_pos' (fun j _ => hρ.isPSD.diag_re_nonneg j)
    ⟨i₀, Finset.mem_univ i₀, hi₀⟩

lemma LoewnerLE.refl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : A ≼ₗ A := by
  simpa [LoewnerLE] using isPSD_zero d

lemma LoewnerLE.trans {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ}
    (h₁ : A ≼ₗ B) (h₂ : B ≼ₗ C) : A ≼ₗ C := by
  have h : C - A = (C - B) + (B - A) := by abel
  rw [LoewnerLE, h]
  exact h₂.add h₁

lemma LoewnerLE.trace_re_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : A ≼ₗ B) : (Matrix.trace A).re ≤ (Matrix.trace B).re := by
  have htr := h.trace_re_nonneg
  rw [trace_sub, Complex.sub_re] at htr
  linarith

/-! ### Transpose Compatibility (Positive Trace-Preserving Benchmark) -/

lemma vecQuad_transpose_re_of_hermitian {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (v : Fin d → ℂ) :
    (vecQuad ρᵀ v).re = (vecQuad ρ (star v)).re := by
  have hq : vecQuad ρᵀ v = star (vecQuad ρ (star v)) := by
    unfold vecQuad
    simp only [mulVec, dotProduct, transpose_apply, Pi.star_apply,
      star_star, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hρ.eq i) j
    simp only [conjTranspose_apply] at hij
    rw [← hij, star_star]
  rw [hq, RCLike.star_def, Complex.conj_re]

lemma isHermitian_transpose_iff {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρᵀ.IsHermitian ↔ ρ.IsHermitian := by
  constructor <;> intro h <;> ext i j
  · have hij := congrFun (congrFun h.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using hij
  · have hij := congrFun (congrFun h.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using hij

lemma IsPSD.transpose {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPSD ρ) :
    IsPSD ρᵀ := by
  refine ⟨(isHermitian_transpose_iff ρ).mpr hρ.1, fun v => ?_⟩
  rw [vecQuad_transpose_re_of_hermitian hρ.1]
  exact hρ.2 (star v)

lemma IsPD.transpose {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPD ρ) :
    IsPD ρᵀ := by
  refine ⟨(isHermitian_transpose_iff ρ).mpr hρ.1, fun v hv => ?_⟩
  rw [vecQuad_transpose_re_of_hermitian hρ.1]
  apply hρ.2 (star v)
  intro hs
  exact hv (star_eq_zero.mp hs)

lemma IsDensityMatrix.transpose {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix ρᵀ :=
  ⟨hρ.1.transpose, by rw [trace_transpose, hρ.2]⟩

lemma IsFaithfulState.transpose {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsFaithfulState ρ) : IsFaithfulState ρᵀ :=
  ⟨hρ.1.transpose, by rw [trace_transpose, hρ.2]⟩

/-! ## 2. Physical CPTP Channels and Positive Trace-Preserving Maps -/

/-- Finite-Kraus Completely Positive Trace-Preserving (CPTP) quantum channel
    `Φ(ρ) = ∑ k, K_k ρ K_kᴴ` with `∑ k, K_kᴴ K_k = I`. -/
structure CPTPMap (d₁ d₂ : ℕ) where
  r : ℕ
  K : Fin r → Matrix (Fin d₂) (Fin d₁) ℂ
  trace_preserving : ∑ k : Fin r, (K k)ᴴ * (K k) = 1

/-- Schrödinger-picture action of a CPTP channel on an operator `ρ`. -/
def CPTPMap.apply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ :=
  ∑ k : Fin Φ.r, (Φ.K k) * ρ * (Φ.K k)ᴴ

/-- Heisenberg-picture adjoint unital CP map `Φ†(A) = ∑ k, K_kᴴ A K_k`. -/
def CPTPMap.dualApply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  ∑ k : Fin Φ.r, (Φ.K k)ᴴ * A * (Φ.K k)

lemma CPTPMap.apply_zero {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) :
    Φ.apply 0 = 0 := by
  simp [CPTPMap.apply]

lemma CPTPMap.apply_add {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A B : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Φ.apply (A + B) = Φ.apply A + Φ.apply B := by
  simp only [CPTPMap.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma CPTPMap.apply_sub {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A B : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Φ.apply (A - B) = Φ.apply A - Φ.apply B := by
  simp only [CPTPMap.apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma CPTPMap.apply_smul {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Φ.apply (c • A) = c • Φ.apply A := by
  simp only [CPTPMap.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- `CPTPMap.apply` bundled as a `ℂ`-linear map. -/
def CPTPMap.toLinearMap {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) :
    Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ where
  toFun := Φ.apply
  map_add' := Φ.apply_add
  map_smul' := Φ.apply_smul

lemma CPTPMap.map_hermitian {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : ρ.IsHermitian) :
    (Φ.apply ρ).IsHermitian := by
  rw [IsHermitian, CPTPMap.apply, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hρ.eq]

lemma CPTPMap.map_psd {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : IsPSD ρ) :
    IsPSD (Φ.apply ρ) :=
  isPSD_sum Finset.univ _ (fun k _ => hρ.conj (Φ.K k))

lemma CPTPMap.map_loewner {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {A B : Matrix (Fin d₁) (Fin d₁) ℂ} (h : A ≼ₗ B) :
    Φ.apply A ≼ₗ Φ.apply B := by
  rw [LoewnerLE, ← Φ.apply_sub]
  exact Φ.map_psd h

lemma CPTPMap.map_trace {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Matrix.trace (Φ.apply ρ) = Matrix.trace ρ := by
  rw [CPTPMap.apply, trace_sum]
  have hcycle : ∀ k : Fin Φ.r,
      Matrix.trace ((Φ.K k) * ρ * (Φ.K k)ᴴ) = Matrix.trace (((Φ.K k)ᴴ * (Φ.K k)) * ρ) := by
    intro k
    rw [Matrix.trace_mul_cycle (Φ.K k) ρ (Φ.K k)ᴴ, Matrix.mul_assoc]
  simp_rw [hcycle, ← trace_sum, ← Finset.sum_mul, Φ.trace_preserving, one_mul]

lemma CPTPMap.map_density {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.map_psd hρ.1, by rw [Φ.map_trace, hρ.2]⟩

lemma CPTPMap.dualApply_one {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) :
    Φ.dualApply 1 = 1 := by
  simp [CPTPMap.dualApply, Φ.trace_preserving]

lemma CPTPMap.dualApply_psd {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {A : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) :
    IsPSD (Φ.dualApply A) :=
  isPSD_sum Finset.univ _ (fun k _ => by simpa using hA.conj (Φ.K k)ᴴ)

lemma CPTPMap.trace_apply_mul {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) (A : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix.trace (Φ.apply ρ * A) = Matrix.trace (ρ * Φ.dualApply A) := by
  simp only [CPTPMap.apply, CPTPMap.dualApply, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    Matrix.trace (Φ.K k * ρ * (Φ.K k)ᴴ * A)
        = Matrix.trace (Φ.K k * (ρ * ((Φ.K k)ᴴ * A))) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((ρ * ((Φ.K k)ᴴ * A)) * Φ.K k) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ρ * ((Φ.K k)ᴴ * A * Φ.K k)) := by simp [Matrix.mul_assoc]

/-- Identity CPTP channel on dimension `d`. -/
def CPTPMap.id (d : ℕ) : CPTPMap d d where
  r := 1
  K := fun _ => 1
  trace_preserving := by simp

@[simp]
lemma CPTPMap.id_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (CPTPMap.id d).apply ρ = ρ := by
  unfold CPTPMap.apply CPTPMap.id
  dsimp only
  rw [Fin.sum_univ_one]
  simp

/-- Composition `Ψ ∘ Φ` of two CPTP channels. -/
def CPTPMap.comp {d₁ d₂ d₃ : ℕ} (Ψ : CPTPMap d₂ d₃) (Φ : CPTPMap d₁ d₂) :
    CPTPMap d₁ d₃ where
  r := Ψ.r * Φ.r
  K := fun p => Ψ.K (finProdFinEquiv.symm p).1 * Φ.K (finProdFinEquiv.symm p).2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_assoc]
    have hinner : ∀ a : Fin Ψ.r,
        (∑ b : Fin Φ.r, (Φ.K b)ᴴ * ((Ψ.K a)ᴴ * (Ψ.K a * Φ.K b))) =
        ∑ b : Fin Φ.r, (Φ.K b)ᴴ * (((Ψ.K a)ᴴ * Ψ.K a) * Φ.K b) := by
      intro a; refine Finset.sum_congr rfl fun b _ => by simp [Matrix.mul_assoc]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hsum : ∀ b : Fin Φ.r,
        (∑ a : Fin Ψ.r, (Φ.K b)ᴴ * (((Ψ.K a)ᴴ * Ψ.K a) * Φ.K b)) =
        (Φ.K b)ᴴ * ((∑ a : Fin Ψ.r, (Ψ.K a)ᴴ * Ψ.K a) * Φ.K b) := by
      intro b
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    simp_rw [hsum, Ψ.trace_preserving, Matrix.one_mul, Φ.trace_preserving]

lemma CPTPMap.comp_apply {d₁ d₂ d₃ : ℕ} (Ψ : CPTPMap d₂ d₃) (Φ : CPTPMap d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  change (∑ p : Fin (Ψ.r * Φ.r),
    (Ψ.K (finProdFinEquiv.symm p).1 * Φ.K (finProdFinEquiv.symm p).2) * ρ *
      (Ψ.K (finProdFinEquiv.symm p).1 * Φ.K (finProdFinEquiv.symm p).2)ᴴ) =
    ∑ a : Fin Ψ.r, Ψ.K a * (∑ b : Fin Φ.r, Φ.K b * ρ * (Φ.K b)ᴴ) * (Ψ.K a)ᴴ
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, conjTranspose_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrect : ∀ {m₁ m₂ m₃ : ℕ} (L : Matrix (Fin m₁) (Fin m₂) ℂ)
      (f : Fin Φ.r → Matrix (Fin m₂) (Fin m₂) ℂ) (R : Matrix (Fin m₂) (Fin m₃) ℂ),
      (∑ b : Fin Φ.r, L * f b * R) = L * (∑ b : Fin Φ.r, f b) * R := by
    intro m₁ m₂ m₃ L f R
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  rw [← hrect (Ψ.K a) (fun b => Φ.K b * ρ * (Φ.K b)ᴴ) (Ψ.K a)ᴴ]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_assoc]

/-- Positive Trace-Preserving (PTP) linear map (need not be completely positive). -/
structure PTPMap (d₁ d₂ : ℕ) where
  toLinearMap : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ
  map_psd : ∀ ρ, IsPSD ρ → IsPSD (toLinearMap ρ)
  map_trace : ∀ ρ, Matrix.trace (toLinearMap ρ) = Matrix.trace ρ

/-- Every physical CPTP channel induces a Positive Trace-Preserving map. -/
def CPTPMap.toPTPMap {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) : PTPMap d₁ d₂ where
  toLinearMap := Φ.toLinearMap
  map_psd := fun _ h => Φ.map_psd h
  map_trace := Φ.map_trace

/-- Matrix transposition `ρ ↦ ρᵀ` as a legitimate Positive Trace-Preserving map. -/
def transposePTPMap (d : ℕ) : PTPMap d d where
  toLinearMap :=
    { toFun := Matrix.transpose
      map_add' := fun A B => transpose_add A B
      map_smul' := fun c A => transpose_smul c A }
  map_psd := fun _ h => h.transpose
  map_trace := fun ρ => trace_transpose ρ

@[simp]
lemma transposePTPMap_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (transposePTPMap d).toLinearMap ρ = ρᵀ := rfl

/-! ## 3. Flattened Kronecker Tensor Products and Tensor Powers -/

/-- Flattened Kronecker tensor product on `Fin (d₁ * d₂)` via `finProdFinEquiv`. -/
def matTensor {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  Matrix.of fun p q =>
    A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
    B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

infixl:70 " ⊗ₘ " => matTensor

lemma matTensor_apply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (p q : Fin (d₁ * d₂)) :
    (A ⊗ₘ B) p q =
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl

lemma matTensor_conjTranspose {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A ⊗ₘ B)ᴴ = Aᴴ ⊗ₘ Bᴴ := by
  ext p q
  simp [matTensor_apply, conjTranspose_apply]

lemma matTensor_transpose {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A ⊗ₘ B)ᵀ = Aᵀ ⊗ₘ Bᵀ := by
  ext p q
  simp [matTensor_apply]

lemma matTensor_one (d₁ d₂ : ℕ) :
    (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  ext p q
  rw [matTensor_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
      fun heq => hpq (finProdFinEquiv.symm.injective heq)
    have hrhs : (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) p q = 0 :=
      Matrix.one_apply_ne hpq
    rw [hrhs]
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [Matrix.one_apply_ne h2, mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

lemma matTensor_add_left {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ + A₂) ⊗ₘ B = (A₁ ⊗ₘ B) + (A₂ ⊗ₘ B) := by
  ext p q
  simp [matTensor_apply, add_mul]

lemma matTensor_add_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (B₁ + B₂) = (A ⊗ₘ B₁) + (A ⊗ₘ B₂) := by
  ext p q
  simp [matTensor_apply, mul_add]

lemma matTensor_sum_left {d₁ d₂ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (∑ i ∈ s, f i) ⊗ₘ B = ∑ i ∈ s, (f i ⊗ₘ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [matTensor_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matTensor_add_left, ih, Finset.sum_insert ha]

lemma matTensor_sum_right {d₁ d₂ : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (g : ι → Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (∑ j ∈ s, g j) = ∑ j ∈ s, (A ⊗ₘ g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [matTensor_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matTensor_add_right, ih, Finset.sum_insert ha]

/-- Rectangular Kronecker tensor product for Kraus operators `K₁ ⊗ₖ K₂`. -/
def matTensorRect {r₁ c₁ r₂ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℂ)
    (B : Matrix (Fin r₂) (Fin c₂) ℂ) : Matrix (Fin (r₁ * r₂)) (Fin (c₁ * c₂)) ℂ :=
  Matrix.of fun p q =>
    A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
    B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

lemma matTensorRect_conjTranspose {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℂ) (B : Matrix (Fin r₂) (Fin c₂) ℂ) :
    (matTensorRect A B)ᴴ = matTensorRect Aᴴ Bᴴ := by
  ext p q
  simp [matTensorRect, conjTranspose_apply]

lemma matTensorRect_mul {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (A₁ : Matrix (Fin a₁) (Fin b₁) ℂ) (A₂ : Matrix (Fin b₁) (Fin c₁) ℂ)
    (B₁ : Matrix (Fin a₂) (Fin b₂) ℂ) (B₂ : Matrix (Fin b₂) (Fin c₂) ℂ) :
    matTensorRect A₁ B₁ * matTensorRect A₂ B₂ = matTensorRect (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  simp only [Matrix.mul_apply, matTensorRect, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matTensor_eq_rect {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ B = matTensorRect A B := rfl

lemma matTensor_mul {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ ⊗ₘ B₁) * (A₂ ⊗ₘ B₂) = (A₁ * A₂) ⊗ₘ (B₁ * B₂) :=
  matTensorRect_mul A₁ A₂ B₁ B₂

lemma matTensor_trace {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix.trace (A ⊗ₘ B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, matTensor_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Tensor product of vectors `(u ⊗ᵥ w) p = u p₁ * w p₂`. -/
def vecTensor {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) : Fin (d₁ * d₂) → ℂ :=
  fun p => u (finProdFinEquiv.symm p).1 * w (finProdFinEquiv.symm p).2

lemma isHermitian_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₘ B).IsHermitian := by
  rw [IsHermitian, matTensor_conjTranspose, hA.eq, hB.eq]

/-- Helper: `I ⊗ B` is positive semidefinite whenever `B` is positive semidefinite. -/
lemma isPSD_one_matTensor {d₁ d₂ : ℕ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hB : IsPSD B) : IsPSD ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) := by
  refine ⟨isHermitian_matTensor isHermitian_one hB.1, fun v => ?_⟩
  have hq : vecQuad ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) v =
      ∑ i : Fin d₁, vecQuad B (fun j => v (finProdFinEquiv (i, j))) := by
    simp only [vecQuad, mulVec, dotProduct, matTensor_apply, Matrix.one_apply,
      Pi.star_apply]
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
  exact Finset.sum_nonneg fun i _ => hB.2 _

/-- Helper: `A ⊗ I` is positive semidefinite whenever `A` is positive semidefinite. -/
lemma isPSD_matTensor_one {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hA : IsPSD A) : IsPSD (A ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
  refine ⟨isHermitian_matTensor hA.1 isHermitian_one, fun v => ?_⟩
  have hq : vecQuad (A ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) v =
      ∑ j : Fin d₂, vecQuad A (fun i => v (finProdFinEquiv (i, j))) := by
    simp only [vecQuad, mulVec, dotProduct, matTensor_apply, Matrix.one_apply,
      Pi.star_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun i' _ => by simp [hj'.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hq, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hA.2 _

/-- Tensor product of CPTP channels `Φ₁ ⊗ Φ₂`. -/
def CPTPMap.tensor {d₁ d₂ d₁' d₂' : ℕ} (Φ₁ : CPTPMap d₁ d₂) (Φ₂ : CPTPMap d₁' d₂') :
    CPTPMap (d₁ * d₁') (d₂ * d₂') where
  r := Φ₁.r * Φ₂.r
  K := fun p =>
    matTensorRect (Φ₁.K (finProdFinEquiv.symm p).1) (Φ₂.K (finProdFinEquiv.symm p).2)
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, matTensorRect_conjTranspose, matTensorRect_mul]
    rw [Fintype.sum_prod_type]
    change (∑ a : Fin Φ₁.r, ∑ b : Fin Φ₂.r,
      ((Φ₁.K a)ᴴ * Φ₁.K a) ⊗ₘ ((Φ₂.K b)ᴴ * Φ₂.K b)) = 1
    simp_rw [← matTensor_sum_right, Φ₂.trace_preserving, ← matTensor_sum_left,
      Φ₁.trace_preserving, matTensor_one]

lemma CPTPMap.tensor_apply {d₁ d₂ d₁' d₂' : ℕ}
    (Φ₁ : CPTPMap d₁ d₂) (Φ₂ : CPTPMap d₁' d₂')
    (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (ρ₂ : Matrix (Fin d₁') (Fin d₁') ℂ) :
    (Φ₁.tensor Φ₂).apply (ρ₁ ⊗ₘ ρ₂) = (Φ₁.apply ρ₁) ⊗ₘ (Φ₂.apply ρ₂) := by
  change (∑ p : Fin (Φ₁.r * Φ₂.r),
    matTensorRect (Φ₁.K (finProdFinEquiv.symm p).1) (Φ₂.K (finProdFinEquiv.symm p).2) *
      (ρ₁ ⊗ₘ ρ₂) *
      (matTensorRect (Φ₁.K (finProdFinEquiv.symm p).1) (Φ₂.K (finProdFinEquiv.symm p).2))ᴴ) =
    (∑ a : Fin Φ₁.r, Φ₁.K a * ρ₁ * (Φ₁.K a)ᴴ) ⊗ₘ
    (∑ b : Fin Φ₂.r, Φ₂.K b * ρ₂ * (Φ₂.K b)ᴴ)
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, matTensor_eq_rect,
    matTensorRect_conjTranspose, matTensorRect_mul]
  rw [Fintype.sum_prod_type]
  change (∑ a : Fin Φ₁.r, ∑ b : Fin Φ₂.r,
      (Φ₁.K a * ρ₁ * (Φ₁.K a)ᴴ) ⊗ₘ (Φ₂.K b * ρ₂ * (Φ₂.K b)ᴴ)) =
    (∑ a : Fin Φ₁.r, Φ₁.K a * ρ₁ * (Φ₁.K a)ᴴ) ⊗ₘ
    (∑ b : Fin Φ₂.r, Φ₂.K b * ρ₂ * (Φ₂.K b)ᴴ)
  rw [matTensor_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matTensor_sum_right]

/-- `n`-fold matrix tensor power `ρ^{⊗ n}` on `Fin (d ^ n)`.
    Note: in Lean 4, `d ^ (n + 1)` is judgmentally equal to `d ^ n * d`! -/
def matTensorPow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => 1
  | n + 1 => matTensorPow ρ n ⊗ₘ ρ

/-- `n`-fold CPTP channel tensor power `Φ^{⊗ n}` from `d₁ ^ n` to `d₂ ^ n`. -/
def CPTPMap.tensorPow {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) :
    (n : ℕ) → CPTPMap (d₁ ^ n) (d₂ ^ n)
  | 0 => CPTPMap.id 1
  | n + 1 => (Φ.tensorPow n).tensor Φ

lemma CPTPMap.tensorPow_apply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    ∀ n : ℕ, (Φ.tensorPow n).apply (matTensorPow ρ n) = matTensorPow (Φ.apply ρ) n
  | 0 => by
    change (CPTPMap.id 1).apply 1 = 1
    exact CPTPMap.id_apply 1
  | n + 1 => by
    change ((Φ.tensorPow n).tensor Φ).apply (matTensorPow ρ n ⊗ₘ ρ) =
      matTensorPow (Φ.apply ρ) n ⊗ₘ Φ.apply ρ
    rw [CPTPMap.tensor_apply, CPTPMap.tensorPow_apply Φ ρ n]

lemma matTensorPow_trace {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, Matrix.trace (matTensorPow ρ n) = (Matrix.trace ρ) ^ n
  | 0 => by
    change Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    simp [Matrix.trace]
  | n + 1 => by
    change Matrix.trace (matTensorPow ρ n ⊗ₘ ρ) = (Matrix.trace ρ) ^ (n + 1)
    rw [matTensor_trace, matTensorPow_trace ρ n, pow_succ]

lemma matTensorPow_transpose {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, (matTensorPow ρ n)ᵀ = matTensorPow ρᵀ n
  | 0 => by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ)ᵀ = 1
    exact transpose_one
  | n + 1 => by
    change (matTensorPow ρ n ⊗ₘ ρ)ᵀ = matTensorPow ρᵀ n ⊗ₘ ρᵀ
    rw [matTensor_transpose, matTensorPow_transpose ρ n]

/-! ## 4. Quantum Statistical Experiments, Catalysis, and Asymptotic Rate Bounds -/

/-- An `h`-hypothesis quantum statistical experiment on a `d`-dimensional Hilbert space. -/
abbrev Experiment (h d : ℕ) := Fin h → Matrix (Fin d) (Fin d) ℂ

/-- A physically valid experiment: every row `X i` is a trace-one density matrix. -/
def IsValidExperiment {h d : ℕ} (X : Experiment h d) : Prop :=
  ∀ i : Fin h, IsDensityMatrix (X i)

/-- A faithful (full-rank) experiment: every row `X i` is a strictly positive definite state. -/
def IsFaithfulExperiment {h d : ℕ} (X : Experiment h d) : Prop :=
  ∀ i : Fin h, IsFaithfulState (X i)

lemma IsFaithfulExperiment.isValid {h d : ℕ} {X : Experiment h d}
    (hX : IsFaithfulExperiment X) : IsValidExperiment X :=
  fun i => (hX i).isDensityMatrix

/-- Simultaneous transposition `Xᵀ = (X_0ᵀ, ..., X_{h-1}ᵀ)` of an experiment. -/
def expTranspose {h d : ℕ} (X : Experiment h d) : Experiment h d :=
  fun i => (X i)ᵀ

lemma IsValidExperiment.transpose {h d : ℕ} {X : Experiment h d}
    (hX : IsValidExperiment X) : IsValidExperiment (expTranspose X) :=
  fun i => (hX i).transpose

lemma IsFaithfulExperiment.transpose {h d : ℕ} {X : Experiment h d}
    (hX : IsFaithfulExperiment X) : IsFaithfulExperiment (expTranspose X) :=
  fun i => (hX i).transpose

/-- Row-wise tensor product `(X ⊗ₑ Y) i = X i ⊗ₘ Y i` of two `h`-hypothesis experiments. -/
def expTensor {h d₁ d₂ : ℕ} (X : Experiment h d₁) (Y : Experiment h d₂) :
    Experiment h (d₁ * d₂) :=
  fun i => X i ⊗ₘ Y i

infixl:70 " ⊗ₑ " => expTensor

/-- Row-wise `n`-fold tensor power `X^{⊗ n}` of an experiment. -/
def expTensorPow {h d : ℕ} (X : Experiment h d) (n : ℕ) : Experiment h (d ^ n) :=
  fun i => matTensorPow (X i) n

/-- Zero-error exact convertibility by a single common physical CPTP channel. -/
def ExactConvertible {h d₁ d₂ : ℕ} (X : Experiment h d₁) (Y : Experiment h d₂) : Prop :=
  ∃ Φ : CPTPMap d₁ d₂, ∀ i : Fin h, Φ.apply (X i) = Y i

/-- Zero-error exact convertibility by a common Positive Trace-Preserving (PTP) map. -/
def PTPConvertible {h d₁ d₂ : ℕ} (X : Experiment h d₁) (Y : Experiment h d₂) : Prop :=
  ∃ Ψ : PTPMap d₁ d₂, ∀ i : Fin h, Ψ.toLinearMap (X i) = Y i

lemma ExactConvertible.toPTP {h d₁ d₂ : ℕ} {X : Experiment h d₁} {Y : Experiment h d₂}
    (hXY : ExactConvertible X Y) : PTPConvertible X Y := by
  rcases hXY with ⟨Φ, hΦ⟩
  exact ⟨Φ.toPTPMap, hΦ⟩

/-- Every experiment is exactly convertible to its simultaneous transpose via a PTP map! -/
theorem ptpConvertible_expTranspose {h d : ℕ} (X : Experiment h d) :
    PTPConvertible X (expTranspose X) :=
  ⟨transposePTPMap d, fun _ => rfl⟩

lemma ExactConvertible.refl {h d : ℕ} (X : Experiment h d) :
    ExactConvertible X X :=
  ⟨CPTPMap.id d, fun i => CPTPMap.id_apply (X i)⟩

lemma ExactConvertible.trans {h d₁ d₂ d₃ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} {Z : Experiment h d₃}
    (hXY : ExactConvertible X Y) (hYZ : ExactConvertible Y Z) :
    ExactConvertible X Z := by
  rcases hXY with ⟨Φ, hΦ⟩
  rcases hYZ with ⟨Ψ, hΨ⟩
  exact ⟨Ψ.comp Φ, fun i => by rw [CPTPMap.comp_apply, hΦ i, hΨ i]⟩

lemma ExactConvertible.tensor {h d₁ d₂ d₁' d₂' : ℕ}
    {X₁ : Experiment h d₁} {Y₁ : Experiment h d₂}
    {X₂ : Experiment h d₁'} {Y₂ : Experiment h d₂'}
    (h₁ : ExactConvertible X₁ Y₁) (h₂ : ExactConvertible X₂ Y₂) :
    ExactConvertible (X₁ ⊗ₑ X₂) (Y₁ ⊗ₑ Y₂) := by
  rcases h₁ with ⟨Φ₁, hΦ₁⟩
  rcases h₂ with ⟨Φ₂, hΦ₂⟩
  exact ⟨Φ₁.tensor Φ₂, fun i => by
    simp [expTensor, CPTPMap.tensor_apply, hΦ₁ i, hΦ₂ i]⟩

lemma ExactConvertible.tensorPow {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hXY : ExactConvertible X Y) (n : ℕ) :
    ExactConvertible (expTensorPow X n) (expTensorPow Y n) := by
  rcases hXY with ⟨Φ, hΦ⟩
  exact ⟨Φ.tensorPow n, fun i => by
    simp [expTensorPow, CPTPMap.tensorPow_apply, hΦ i]⟩

/-- Pairwise non-orthogonal catalyst experiment: valid states with `Re Tr(C_i C_j) > 0` for all `i, j`. -/
def IsPairwiseNonOrthogonal {h d_c : ℕ} (C : Experiment h d_c) : Prop :=
  0 < d_c ∧ IsValidExperiment C ∧ ∀ i j : Fin h, 0 < (Matrix.trace (C i * C j)).re

/-- Exact catalytic convertibility using a specific independent-return catalyst `C`. -/
def CatalyticConvertibleWith {h d₁ d₂ d_c : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) (C : Experiment h d_c) : Prop :=
  ExactConvertible (X ⊗ₑ C) (Y ⊗ₑ C)

/-- Exact catalytic convertibility using some finite-dimensional pairwise non-orthogonal catalyst. -/
def CatalyticConvertible {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) : Prop :=
  ∃ (d_c : ℕ) (C : Experiment h d_c),
    IsPairwiseNonOrthogonal C ∧ CatalyticConvertibleWith X Y C

/-- Exact catalytic convertibility using a faithful (same full-support) catalyst. -/
def FaithfulCatalyticConvertible {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) : Prop :=
  ∃ (d_c : ℕ) (C : Experiment h d_c),
    0 < d_c ∧ IsFaithfulExperiment C ∧ CatalyticConvertibleWith X Y C

/-! ### Universal Monotone Rate & Catalytic Cancellation Meta-Theorems -/

/-- An abstract experiment monotone `φ` on a domain `Dom` of `h`-hypothesis experiments:
    non-decreasing under common CPTP maps (`X → Y ⟹ φ(X) ≤ φ(Y)`),
    multiplicative under tensor products (`φ(A ⊗ B) = φ(A) * φ(B)`), and `φ(I_1) = 1`. -/
structure GlobalMonotone (h : ℕ) where
  Dom : ∀ {d : ℕ}, Experiment h d → Prop
  val : ∀ {d : ℕ}, Experiment h d → ℝ
  dom_unit : Dom (fun _ : Fin h => (1 : Matrix (Fin 1) (Fin 1) ℂ))
  val_unit : val (fun _ : Fin h => (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1
  dom_tensor : ∀ {d₁ d₂ : ℕ} {A : Experiment h d₁} {B : Experiment h d₂},
    Dom A → Dom B → Dom (A ⊗ₑ B)
  val_tensor : ∀ {d₁ d₂ : ℕ} {A : Experiment h d₁} {B : Experiment h d₂},
    Dom A → Dom B → val (A ⊗ₑ B) = val A * val B
  cptp_mono : ∀ {d₁ d₂ : ℕ} {A : Experiment h d₁} {B : Experiment h d₂},
    Dom A → Dom B → ExactConvertible A B → val A ≤ val B

lemma GlobalMonotone.dom_tensorPow {h d : ℕ} (M : GlobalMonotone h)
    {X : Experiment h d} (hX : M.Dom X) :
    ∀ n : ℕ, M.Dom (expTensorPow X n)
  | 0 => M.dom_unit
  | n + 1 => M.dom_tensor (M.dom_tensorPow hX n) hX

lemma GlobalMonotone.val_tensorPow {h d : ℕ} (M : GlobalMonotone h)
    {X : Experiment h d} (hX : M.Dom X) :
    ∀ n : ℕ, M.val (expTensorPow X n) = (M.val X) ^ n
  | 0 => M.val_unit
  | n + 1 => by
    change M.val (expTensorPow X n ⊗ₑ X) = (M.val X) ^ (n + 1)
    rw [M.val_tensor (M.dom_tensorPow hX n) hX, M.val_tensorPow hX n, pow_succ]

/-- Catalytic cancellation inequality: if `X^{⊗ n} ⊗ C → Y^{⊗ m} ⊗ C` with `M.val C > 0`,
    then `(M.val X) ^ n ≤ (M.val Y) ^ m`. -/
theorem GlobalMonotone.pow_le_of_catalytic {h d₁ d₂ d_c : ℕ} (M : GlobalMonotone h)
    {X : Experiment h d₁} {Y : Experiment h d₂} {C : Experiment h d_c}
    (hX : M.Dom X) (hY : M.Dom Y) (hC : M.Dom C) (hC_pos : 0 < M.val C)
    (n m : ℕ)
    (hconv : CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) C) :
    (M.val X) ^ n ≤ (M.val Y) ^ m := by
  have hdomL := M.dom_tensor (M.dom_tensorPow hX n) hC
  have hdomR := M.dom_tensor (M.dom_tensorPow hY m) hC
  have hle := M.cptp_mono hdomL hdomR hconv
  rw [M.val_tensor (M.dom_tensorPow hX n) hC,
      M.val_tensor (M.dom_tensorPow hY m) hC,
      M.val_tensorPow hX n, M.val_tensorPow hY m] at hle
  exact le_of_mul_le_mul_right hle hC_pos

/-- Universal asymptotic rate obstruction theorem (with arbitrary positive-value catalyst):
    if `0 < φ(Y) < φ(X) < 1`, then `log φ(X) / log φ(Y) < 1`, and for all `n, m ≥ 1` with
    `m / n > log φ(X) / log φ(Y)`, NO catalytic (nor unassisted) zero-error CPTP conversion
    `X^{⊗ n} ⊗ C → Y^{⊗ m} ⊗ C` can exist! -/
theorem GlobalMonotone.rate_obstruction_catalytic {h d₁ d₂ d_c : ℕ} (M : GlobalMonotone h)
    {X : Experiment h d₁} {Y : Experiment h d₂} {C : Experiment h d_c}
    (hX : M.Dom X) (hY : M.Dom Y) (hC : M.Dom C) (hC_pos : 0 < M.val C)
    (hY_pos : 0 < M.val Y) (hYX : M.val Y < M.val X) (hX_lt1 : M.val X < 1)
    {n m : ℕ} (hn : 0 < n)
    (hrate : Real.log (M.val X) / Real.log (M.val Y) < (m : ℝ) / (n : ℝ)) :
    ¬ CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) C := by
  intro hconv
  have hpow := M.pow_le_of_catalytic hX hY hC hC_pos n m hconv
  have hX_pos : 0 < M.val X := lt_trans hY_pos hYX
  have hY_lt1 : M.val Y < 1 := lt_trans hYX hX_lt1
  have hlogY_neg : Real.log (M.val Y) < 0 := Real.log_neg hY_pos hY_lt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pow : Real.log ((M.val X) ^ n) ≤ Real.log ((M.val Y) ^ m) :=
    Real.log_le_log (pow_pos hX_pos n) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hdiv : (m : ℝ) * Real.log (M.val Y) < (n : ℝ) * Real.log (M.val X) := by
    have h1 : Real.log (M.val X) / Real.log (M.val Y) * (n : ℝ) < (m : ℝ) :=
      (lt_div_iff₀ hn_pos).mp hrate
    have h2 : (m : ℝ) * Real.log (M.val Y) <
        (Real.log (M.val X) / Real.log (M.val Y) * (n : ℝ)) * Real.log (M.val Y) :=
      mul_lt_mul_of_neg_right h1 hlogY_neg
    have hne : Real.log (M.val Y) ≠ 0 := ne_of_lt hlogY_neg
    have h3 : (Real.log (M.val X) / Real.log (M.val Y) * (n : ℝ)) * Real.log (M.val Y) =
        (n : ℝ) * Real.log (M.val X) := by
      field_simp [hne]
    linarith
  linarith

/-- Unassisted corollary of `rate_obstruction_catalytic` (using the trivial 1D catalyst `1`). -/
theorem GlobalMonotone.rate_obstruction_exact {h d₁ d₂ : ℕ} (M : GlobalMonotone h)
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : M.Dom X) (hY : M.Dom Y)
    (hY_pos : 0 < M.val Y) (hYX : M.val Y < M.val X) (hX_lt1 : M.val X < 1)
    {n m : ℕ} (hn : 0 < n)
    (hrate : Real.log (M.val X) / Real.log (M.val Y) < (m : ℝ) / (n : ℝ)) :
    ¬ ExactConvertible (expTensorPow X n) (expTensorPow Y m) := by
  intro hexact
  let U1 : Experiment h 1 := fun _ => 1
  have hcat : CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) U1 :=
    hexact.tensor (ExactConvertible.refl U1)
  have hUpos : 0 < M.val U1 := by rw [M.val_unit]; norm_num
  exact M.rate_obstruction_catalytic hX hY M.dom_unit hUpos hY_pos hYX hX_lt1 hn hrate hcat

/-- Single-shot (`1 → 1`) strict impossibility corollary (with or without catalyst). -/
theorem GlobalMonotone.no_single_shot_catalytic {h d₁ d₂ d_c : ℕ} (M : GlobalMonotone h)
    {X : Experiment h d₁} {Y : Experiment h d₂} {C : Experiment h d_c}
    (hX : M.Dom X) (hY : M.Dom Y) (hC : M.Dom C) (hC_pos : 0 < M.val C)
    (hYX : M.val Y < M.val X) :
    ¬ CatalyticConvertibleWith X Y C := by
  intro hconv
  have hle := M.cptp_mono (M.dom_tensor hX hC) (M.dom_tensor hY hC) hconv
  rw [M.val_tensor hX hC, M.val_tensor hY hC] at hle
  have hY_le_X := le_of_mul_le_mul_right hle hC_pos
  linarith

/-! ### Concrete Non-Vacuity Witness for `Basic.lean` -/

/-- Explicit 2-hypothesis 2D diagonal density-matrix experiment witness. -/
def basicWitnessExp : Experiment 2 2 :=
  ![ !![(3 : ℂ) / 4, 0; 0, (1 : ℂ) / 4],
     !![(1 : ℂ) / 4, 0; 0, (3 : ℂ) / 4] ]

theorem basicWitnessExp_isFaithful : IsFaithfulExperiment basicWitnessExp := by
  intro i
  fin_cases i
  · change IsFaithfulState (basicWitnessExp 0)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext r c; fin_cases r <;> fin_cases c <;> norm_num [basicWitnessExp, conjTranspose_apply]
    · intro v hv
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_cases h0 : v 0 = 0
        · right
          intro h1
          apply hv
          ext j; fin_cases j <;> assumption
        · exact Or.inl h0
      have hq : (vecQuad (basicWitnessExp 0) v).re =
          (3 / 4 : ℝ) * Complex.normSq (v 0) + (1 / 4 : ℝ) * Complex.normSq (v 1) := by
        simp only [vecQuad, basicWitnessExp, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Pi.star_apply, RCLike.star_def,
          Complex.add_re, Complex.mul_re, Complex.normSq_apply]
        norm_num
        ring
      rw [hq]
      rcases hne with h0 | h1
      · have hp : 0 < Complex.normSq (v 0) := Complex.normSq_pos.mpr h0
        have hn1 : 0 ≤ Complex.normSq (v 1) := Complex.normSq_nonneg (v 1)
        linarith
      · have hn0 : 0 ≤ Complex.normSq (v 0) := Complex.normSq_nonneg (v 0)
        have hp : 0 < Complex.normSq (v 1) := Complex.normSq_pos.mpr h1
        linarith
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, basicWitnessExp]
      norm_num
  · change IsFaithfulState (basicWitnessExp 1)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext r c; fin_cases r <;> fin_cases c <;> norm_num [basicWitnessExp, conjTranspose_apply]
    · intro v hv
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_cases h0 : v 0 = 0
        · right
          intro h1
          apply hv
          ext j; fin_cases j <;> assumption
        · exact Or.inl h0
      have hq : (vecQuad (basicWitnessExp 1) v).re =
          (1 / 4 : ℝ) * Complex.normSq (v 0) + (3 / 4 : ℝ) * Complex.normSq (v 1) := by
        simp only [vecQuad, basicWitnessExp, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def,
          Complex.add_re, Complex.mul_re, Complex.normSq_apply]
        norm_num
        ring
      rw [hq]
      rcases hne with h0 | h1
      · have hp : 0 < Complex.normSq (v 0) := Complex.normSq_pos.mpr h0
        have hn1 : 0 ≤ Complex.normSq (v 1) := Complex.normSq_nonneg (v 1)
        linarith
      · have hn0 : 0 ≤ Complex.normSq (v 0) := Complex.normSq_nonneg (v 0)
        have hp : 0 < Complex.normSq (v 1) := Complex.normSq_pos.mpr h1
        linarith
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, basicWitnessExp]
      norm_num

end ExpErrorSpectralKernel
