module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite-Dimensional Quantum Channels and Multi-Hypothesis Statistical Experiments

This module establishes the clean-room operator-algebraic foundation for finite-dimensional
quantum statistical experiments:
1. Hermitian quadratic forms, positive semidefinite (`IsPSD`) and strictly positive definite
   (`IsPD`) operators on `Matrix (Fin d) (Fin d) ℂ`, together with equivalence bridges to
   `Matrix.PosSemidef` and `Matrix.PosDef`;
2. Finite-Kraus Completely Positive Trace-Preserving quantum channels (`CPTPMap d₁ d₂`),
   channel composition, Kronecker tensor products, tensor powers, unitary index equivalences,
   and partial-trace discarding channels;
3. Finite-row quantum statistical experiments (`QuantumExperiment m d`), exact unassisted
   CPTP convertibility (`ExactConvertible`), same-support independent-return catalytic
   convertibility (`CatalyticConvertible`), and multi-copy tensor-power structural equivalences.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumReversibility

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Quadratic Forms, Matrix Positivity, and Quantum States -/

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

lemma vecQuad_im_eq_zero_of_isHermitian {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (v : Fin d → ℂ) :
    (vecQuad ρ v).im = 0 := by
  have hself : star (vecQuad ρ v) = vecQuad ρ v := by
    calc star (vecQuad ρ v)
      _ = star (ρ *ᵥ v) ⬝ᵥ v := (star_dotProduct (ρ *ᵥ v) v).symm
      _ = (star v ᵥ* ρᴴ) ⬝ᵥ v := by rw [star_mulVec]
      _ = star v ⬝ᵥ (ρᴴ *ᵥ v) := (dotProduct_mulVec (star v) ρᴴ v).symm
      _ = vecQuad ρ v := by rw [hρ.eq]; rfl
  have him := congrArg Complex.im hself
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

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

/-- Bridge between `IsPSD` and `Matrix.PosSemidef`. -/
lemma isPSD_iff_posSemidef {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} :
    IsPSD ρ ↔ ρ.PosSemidef := by
  constructor
  · rintro ⟨hH, hq⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    exact ⟨hq v, (vecQuad_im_eq_zero_of_isHermitian hH v).symm⟩
  · intro hP
    refine ⟨hP.isHermitian, fun v => ?_⟩
    exact hP.re_dotProduct_nonneg v

/-- Bridge between `IsPD` and `Matrix.PosDef`. -/
lemma isPD_iff_posDef {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} :
    IsPD ρ ↔ ρ.PosDef := by
  constructor
  · rintro ⟨hH, hq⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH (fun v hv => ?_)
    rw [Complex.pos_iff]
    exact ⟨hq v hv, (vecQuad_im_eq_zero_of_isHermitian hH v).symm⟩
  · intro hP
    exact ⟨hP.isHermitian, fun v hv => hP.re_dotProduct_pos hv⟩

lemma IsPD.isPSD {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (h : IsPD ρ) : IsPSD ρ :=
  isPSD_iff_posSemidef.mpr (isPD_iff_posDef.mp h).posSemidef

lemma IsFaithfulState.isDensityMatrix {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (h : IsFaithfulState ρ) : IsDensityMatrix ρ :=
  ⟨h.1.isPSD, h.2⟩

lemma IsDensityMatrix.dim_pos {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (h : IsDensityMatrix ρ) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst hd0
  have htr : Matrix.trace ρ = 0 := by simp [Matrix.trace]
  rw [h.2] at htr
  exact one_ne_zero htr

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

lemma isFaithfulState_one_fin1 :
    IsFaithfulState (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨isPD_one 1, ?_⟩
  simp [Matrix.trace]

/-- Diagonal density matrix from a strictly positive probability vector `p : Fin d → ℝ`. -/
lemma isFaithfulState_diagonal {d : ℕ} (p : Fin d → ℝ)
    (hpos : ∀ i : Fin d, 0 < p i) (hsum : ∑ i : Fin d, p i = 1) :
    IsFaithfulState (Matrix.diagonal (fun i => (p i : ℂ))) := by
  refine ⟨isPD_iff_posDef.mpr ?_, ?_⟩
  · rw [Matrix.posDef_diagonal_iff]
    intro i
    rw [Complex.pos_iff]
    exact ⟨by simpa using hpos i, by simp⟩
  · simp only [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

lemma IsPSD.add {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) : IsPSD (A + B) := by
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  rw [vecQuad_add, Complex.add_re]
  exact add_nonneg (hA.2 v) (hB.2 v)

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

lemma IsPSD.diag_re_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) (i : Fin d) : 0 ≤ (ρ i i).re := by
  have h := hρ.2 (Pi.single i 1)
  rwa [vecQuad_stdBasis] at h

lemma IsPSD.trace_re_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) : 0 ≤ (Matrix.trace ρ).re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => hρ.diag_re_nonneg i)

lemma LoewnerLE.trace_re_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : A ≼ₗ B) : (Matrix.trace A).re ≤ (Matrix.trace B).re := by
  have htr := h.trace_re_nonneg
  rw [trace_sub, Complex.sub_re] at htr
  linarith

/-! ## 2. Completely Positive Trace-Preserving (CPTP) Quantum Channels -/

/-- Finite-Kraus Completely Positive Trace-Preserving (CPTP) quantum channel
    `Φ(ρ) = ∑ k, K_k ρ K_kᴴ` satisfying `∑ k, K_kᴴ K_k = I`. -/
structure CPTPMap (d₁ d₂ : ℕ) where
  r : ℕ
  K : Fin r → Matrix (Fin d₂) (Fin d₁) ℂ
  trace_preserving : ∑ k : Fin r, (K k)ᴴ * (K k) = 1

/-- Schrödinger-picture action of a CPTP channel on an operator `ρ`. -/
def CPTPMap.apply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ :=
  ∑ k : Fin Φ.r, (Φ.K k) * ρ * (Φ.K k)ᴴ

/-- Heisenberg-picture adjoint unital CP map `Φ*(A) = ∑ k, K_kᴴ A K_k`. -/
def CPTPMap.dualApply {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  ∑ k : Fin Φ.r, (Φ.K k)ᴴ * A * (Φ.K k)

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

/-- Unitary reindexing CPTP channel associated with a basis bijection `e : Fin d₁ ≃ Fin d₂`. -/
def CPTPMap.ofEquiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : CPTPMap d₁ d₂ where
  r := 1
  K := fun _ => Matrix.of fun i j => if e j = i then 1 else 0
  trace_preserving := by
    rw [Fin.sum_univ_one]
    ext j₁ j₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : j₁ = j₂
    · subst h
      rw [Finset.sum_eq_single (e j₁)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : e j₁ = i
      · subst h1
        have h2 : e j₂ ≠ e j₁ := fun heq => h (e.injective heq.symm)
        simp [h2]
      · simp [h1]

lemma CPTPMap.ofEquiv_apply {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (CPTPMap.ofEquiv e).apply ρ = ρ.submatrix e.symm e.symm := by
  unfold CPTPMap.apply CPTPMap.ofEquiv
  dsimp only
  rw [Fin.sum_univ_one]
  ext i₁ i₂
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, submatrix_apply]
  rw [Finset.sum_eq_single (e.symm i₂)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e.symm i₁)]
    · simp
    · intro j _ hj
      have hne : e j ≠ i₁ := fun heq => hj (by rw [← heq, e.symm_apply_apply])
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro j _ hj
    have hne : e j ≠ i₂ := fun heq => hj (by rw [← heq, e.symm_apply_apply])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## 3. Kronecker Tensor Products, Partial Trace, and Tensor Powers -/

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

lemma matTensor_eq_kronecker_submatrix {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ B = (Matrix.kroneckerMap (· * ·) A B).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext p q
  rfl

lemma matTensor_conjTranspose {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A ⊗ₘ B)ᴴ = Aᴴ ⊗ₘ Bᴴ := by
  ext p q
  simp [matTensor_apply, conjTranspose_apply]

lemma matTensor_one (d₁ d₂ : ℕ) :
    (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  ext p q
  rw [matTensor_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
      fun heq => hpq (finProdFinEquiv.symm.injective heq)
    rw [Matrix.one_apply_ne hpq]
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [Matrix.one_apply_ne h2, mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

lemma matTensor_add_left {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ + A₂) ⊗ₘ B = (A₁ ⊗ₘ B) + (A₂ ⊗ₘ B) := by
  ext p q; simp [matTensor_apply, add_mul]

lemma matTensor_add_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (B₁ + B₂) = (A ⊗ₘ B₁) + (A ⊗ₘ B₂) := by
  ext p q; simp [matTensor_apply, mul_add]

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
  ext p q; simp [matTensorRect, conjTranspose_apply]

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

lemma IsPSD.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A ⊗ₘ B) := by
  rw [isPSD_iff_posSemidef, matTensor_eq_kronecker_submatrix]
  exact ((isPSD_iff_posSemidef.mp hA).kronecker (isPSD_iff_posSemidef.mp hB)).submatrix _

lemma IsPD.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPD A) (hB : IsPD B) :
    IsPD (A ⊗ₘ B) := by
  rw [isPD_iff_posDef, matTensor_eq_kronecker_submatrix]
  exact ((isPD_iff_posDef.mp hA).kronecker (isPD_iff_posDef.mp hB)).submatrix
    finProdFinEquiv.symm.injective

lemma IsDensityMatrix.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    IsDensityMatrix (A ⊗ₘ B) :=
  ⟨hA.1.matTensor hB.1, by rw [matTensor_trace, hA.2, hB.2, one_mul]⟩

lemma IsFaithfulState.matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsFaithfulState A) (hB : IsFaithfulState B) :
    IsFaithfulState (A ⊗ₘ B) :=
  ⟨hA.1.matTensor hB.1, by rw [matTensor_trace, hA.2, hB.2, one_mul]⟩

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
  simp only [Equiv.symm_apply_apply, matTensorRect_conjTranspose]
  have hmul : ∀ a : Fin Φ₁.r, ∀ b : Fin Φ₂.r,
      matTensorRect (Φ₁.K a) (Φ₂.K b) * (ρ₁ ⊗ₘ ρ₂) * matTensorRect (Φ₁.K a)ᴴ (Φ₂.K b)ᴴ =
      (Φ₁.K a * ρ₁ * (Φ₁.K a)ᴴ) ⊗ₘ (Φ₂.K b * ρ₂ * (Φ₂.K b)ᴴ) := by
    intro a b
    change matTensorRect (Φ₁.K a) (Φ₂.K b) * matTensorRect ρ₁ ρ₂ *
        matTensorRect (Φ₁.K a)ᴴ (Φ₂.K b)ᴴ =
      matTensorRect (Φ₁.K a * ρ₁ * (Φ₁.K a)ᴴ) (Φ₂.K b * ρ₂ * (Φ₂.K b)ᴴ)
    rw [matTensorRect_mul, matTensorRect_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hmul]
  rw [matTensor_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matTensor_sum_right]

/-- Partial-trace CPTP channel `Tr_2 : M_{d₁ * d₂} → M_{d₁}` discarding the second tensor factor. -/
def CPTPMap.discardRight (d₁ d₂ : ℕ) : CPTPMap (d₁ * d₂) d₁ where
  r := d₂
  K := fun j => Matrix.of fun i p => if p = finProdFinEquiv (i, j) then 1 else 0
  trace_preserving := by
    ext p₁ p₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hp : p₁ = p₂
    · subst hp
      let ij := finProdFinEquiv.symm p₁
      rw [Finset.sum_eq_single ij.2]
      · rw [Finset.sum_eq_single ij.1]
        · have heq : p₁ = finProdFinEquiv (ij.1, ij.2) := by
            rw [Prod.mk.eta]
            exact (finProdFinEquiv.apply_symm_apply p₁).symm
          simp [heq]
        · intro i _ hi
          have hne : p₁ ≠ finProdFinEquiv (i, ij.2) := by
            intro h
            apply hi
            have := congrArg (Prod.fst ∘ finProdFinEquiv.symm) h
            simpa [ij] using this.symm
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro j _ hj
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : p₁ ≠ finProdFinEquiv (i, j) := by
          intro h
          apply hj
          have := congrArg (Prod.snd ∘ finProdFinEquiv.symm) h
          simpa [ij] using this.symm
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : p₁ = finProdFinEquiv (i, j)
      · subst h1
        have h2 : p₂ ≠ finProdFinEquiv (i, j) := Ne.symm hp
        simp [h2]
      · simp [h1]

lemma CPTPMap.discardRight_apply_matTensor {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (CPTPMap.discardRight d₁ d₂).apply (A ⊗ₘ B) = Matrix.trace B • A := by
  unfold CPTPMap.apply CPTPMap.discardRight
  dsimp only
  ext i₁ i₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (i₂, j))]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (finProdFinEquiv (i₁, j))]
    · simp [matTensor_apply, mul_comm]
    · intro p _ hp; simp [hp]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro p _ hp; simp [hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `n`-fold matrix tensor power `ρ^{⊗ n}` on `Fin (d ^ n)`. -/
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
  | 0 => CPTPMap.id_apply 1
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

lemma IsDensityMatrix.matTensorPow {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∀ n : ℕ, IsDensityMatrix (QuantumReversibility.matTensorPow ρ n)
  | 0 => isFaithfulState_one_fin1.isDensityMatrix
  | n + 1 => (hρ.matTensorPow n).matTensor hρ

lemma IsFaithfulState.matTensorPow {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsFaithfulState ρ) :
    ∀ n : ℕ, IsFaithfulState (QuantumReversibility.matTensorPow ρ n)
  | 0 => isFaithfulState_one_fin1
  | n + 1 => (hρ.matTensorPow n).matTensor hρ

/-! ## 4. Finite-Row Quantum Statistical Experiments and Exact / Catalytic Convertibility -/

/-- A finite `m`-hypothesis quantum statistical experiment on a `d`-dimensional Hilbert space. -/
abbrev QuantumExperiment (m d : ℕ) := Fin m → Matrix (Fin d) (Fin d) ℂ

/-- A physically valid experiment: every hypothesis state `X i` is a trace-one density matrix. -/
def IsValidExperiment {m d : ℕ} (X : QuantumExperiment m d) : Prop :=
  ∀ i : Fin m, IsDensityMatrix (X i)

/-- A faithful (full-rank) experiment: every hypothesis state `X i` is strictly positive definite. -/
def IsFaithfulExperiment {m d : ℕ} (X : QuantumExperiment m d) : Prop :=
  ∀ i : Fin m, IsFaithfulState (X i)

/-- A non-trivial experiment: at least two rows represent distinct quantum states. -/
def IsNontrivialExperiment {m d : ℕ} (X : QuantumExperiment m d) : Prop :=
  ∃ i j : Fin m, X i ≠ X j

lemma IsFaithfulExperiment.isValid {m d : ℕ} {X : QuantumExperiment m d}
    (hX : IsFaithfulExperiment X) : IsValidExperiment X :=
  fun i => (hX i).isDensityMatrix

/-- Row-wise tensor product `(X ⊗ₑ Y) i = X i ⊗ₘ Y i` of two `m`-hypothesis experiments. -/
def expTensor {m d₁ d₂ : ℕ} (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) :
    QuantumExperiment m (d₁ * d₂) :=
  fun i => X i ⊗ₘ Y i

infixl:70 " ⊗ₑ " => expTensor

/-- Row-wise `n`-fold tensor power `X^{⊗ n}` of an experiment. -/
def expTensorPow {m d : ℕ} (X : QuantumExperiment m d) (n : ℕ) : QuantumExperiment m (d ^ n) :=
  fun i => matTensorPow (X i) n

lemma IsValidExperiment.expTensor {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y) :
    IsValidExperiment (X ⊗ₑ Y) :=
  fun i => (hX i).matTensor (hY i)

lemma IsFaithfulExperiment.expTensor {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : IsFaithfulExperiment X) (hY : IsFaithfulExperiment Y) :
    IsFaithfulExperiment (X ⊗ₑ Y) :=
  fun i => (hX i).matTensor (hY i)

lemma IsValidExperiment.expTensorPow {m d : ℕ} {X : QuantumExperiment m d}
    (hX : IsValidExperiment X) (n : ℕ) :
    IsValidExperiment (QuantumReversibility.expTensorPow X n) :=
  fun i => (hX i).matTensorPow n

lemma IsFaithfulExperiment.expTensorPow {m d : ℕ} {X : QuantumExperiment m d}
    (hX : IsFaithfulExperiment X) (n : ℕ) :
    IsFaithfulExperiment (QuantumReversibility.expTensorPow X n) :=
  fun i => (hX i).matTensorPow n

/-- Zero-error exact unassisted convertibility by a single common physical CPTP channel. -/
def ExactConvertible {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) : Prop :=
  ∃ Φ : CPTPMap d₁ d₂, ∀ i : Fin m, Φ.apply (X i) = Y i

/-- Exact catalytic convertibility using a specific independent-return catalyst `C`. -/
def CatalyticConvertibleWith {m d₁ d₂ d_c : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂)
    (C : QuantumExperiment m d_c) : Prop :=
  ExactConvertible (X ⊗ₑ C) (Y ⊗ₑ C)

/-- Exact same-support independent-return catalytic convertibility using a finite-dimensional
    full-support (faithful) catalyst `C` (excluding orthogonal label-leaking catalysts). -/
def CatalyticConvertible {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) : Prop :=
  ∃ (d_c : ℕ) (C : QuantumExperiment m d_c),
    0 < d_c ∧ IsFaithfulExperiment C ∧ CatalyticConvertibleWith X Y C

lemma ExactConvertible.refl {m d : ℕ} (X : QuantumExperiment m d) :
    ExactConvertible X X :=
  ⟨CPTPMap.id d, fun i => CPTPMap.id_apply (X i)⟩

lemma ExactConvertible.trans {m d₁ d₂ d₃ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂} {Z : QuantumExperiment m d₃}
    (hXY : ExactConvertible X Y) (hYZ : ExactConvertible Y Z) :
    ExactConvertible X Z := by
  rcases hXY with ⟨Φ, hΦ⟩
  rcases hYZ with ⟨Ψ, hΨ⟩
  exact ⟨Ψ.comp Φ, fun i => by rw [CPTPMap.comp_apply, hΦ i, hΨ i]⟩

lemma ExactConvertible.tensor {m d₁ d₂ d₁' d₂' : ℕ}
    {X₁ : QuantumExperiment m d₁} {Y₁ : QuantumExperiment m d₂}
    {X₂ : QuantumExperiment m d₁'} {Y₂ : QuantumExperiment m d₂'}
    (h₁ : ExactConvertible X₁ Y₁) (h₂ : ExactConvertible X₂ Y₂) :
    ExactConvertible (X₁ ⊗ₑ X₂) (Y₁ ⊗ₑ Y₂) := by
  rcases h₁ with ⟨Φ₁, hΦ₁⟩
  rcases h₂ with ⟨Φ₂, hΦ₂⟩
  exact ⟨Φ₁.tensor Φ₂, fun i => by
    simp [expTensor, CPTPMap.tensor_apply, hΦ₁ i, hΦ₂ i]⟩

lemma ExactConvertible.tensorPow {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXY : ExactConvertible X Y) (n : ℕ) :
    ExactConvertible (expTensorPow X n) (expTensorPow Y n) := by
  rcases hXY with ⟨Φ, hΦ⟩
  exact ⟨Φ.tensorPow n, fun i => by
    simp [expTensorPow, CPTPMap.tensorPow_apply, hΦ i]⟩

/-- Every exact unassisted conversion induces a same-support catalytic conversion
    (via the trivial 1-dimensional catalyst `1`). -/
lemma ExactConvertible.toCatalytic {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXY : ExactConvertible X Y) :
    CatalyticConvertible X Y := by
  let U1 : QuantumExperiment m 1 := fun _ => 1
  exact ⟨1, U1, Nat.zero_lt_one, fun _ => isFaithfulState_one_fin1,
    hXY.tensor (ExactConvertible.refl U1)⟩

/-! ## 5. Multi-Copy Tensor-Power Structural CPTP Equivalences -/

/-- Index equivalence `(d₁ * d₂) * d₃ ≃ d₁ * (d₂ * d₃)` compatible with `finProdFinEquiv`. -/
def finTensorAssocEquiv (d₁ d₂ d₃ : ℕ) :
    Fin ((d₁ * d₂) * d₃) ≃ Fin (d₁ * (d₂ * d₃)) :=
  finProdFinEquiv.symm.trans <|
    ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin d₃))).trans
      (Equiv.prodAssoc (Fin d₁) (Fin d₂) (Fin d₃))).trans <|
      (Equiv.refl (Fin d₁) |>.prodCongr finProdFinEquiv).trans finProdFinEquiv

lemma exactConvertible_expTensor_assoc {m d₁ d₂ d₃ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) (Z : QuantumExperiment m d₃) :
    ExactConvertible ((X ⊗ₑ Y) ⊗ₑ Z) (X ⊗ₑ (Y ⊗ₑ Z)) := by
  refine ⟨CPTPMap.ofEquiv (finTensorAssocEquiv d₁ d₂ d₃), fun s => ?_⟩
  rw [CPTPMap.ofEquiv_apply]
  ext p q
  simp [expTensor, matTensor_apply, finTensorAssocEquiv, mul_assoc]

lemma exactConvertible_expTensor_assoc_symm {m d₁ d₂ d₃ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) (Z : QuantumExperiment m d₃) :
    ExactConvertible (X ⊗ₑ (Y ⊗ₑ Z)) ((X ⊗ₑ Y) ⊗ₑ Z) := by
  refine ⟨CPTPMap.ofEquiv (finTensorAssocEquiv d₁ d₂ d₃).symm, fun s => ?_⟩
  rw [CPTPMap.ofEquiv_apply]
  ext p q
  simp [expTensor, matTensor_apply, finTensorAssocEquiv, mul_assoc]

/-- Right-unit index equivalence `Fin d ≃ Fin (d * 1)`. -/
def finRightUnitEquiv (d : ℕ) : Fin d ≃ Fin (d * 1) :=
  (Equiv.prodUnique (Fin d) (Fin 1)).symm.trans finProdFinEquiv

lemma exactConvertible_expTensor_unit_right {m d : ℕ} (X : QuantumExperiment m d) :
    ExactConvertible X (X ⊗ₑ (fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
  refine ⟨CPTPMap.ofEquiv (finRightUnitEquiv d), fun s => ?_⟩
  rw [CPTPMap.ofEquiv_apply]
  ext p q
  have hmod : p.modNat = q.modNat := Subsingleton.elim _ _
  simp [expTensor, matTensor_apply, finRightUnitEquiv, Matrix.one_apply, hmod]

lemma exactConvertible_expTensor_unit_right_symm {m d : ℕ} (X : QuantumExperiment m d) :
    ExactConvertible (X ⊗ₑ (fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ))) X := by
  refine ⟨CPTPMap.ofEquiv (finRightUnitEquiv d).symm, fun s => ?_⟩
  rw [CPTPMap.ofEquiv_apply]
  ext i j
  simp [expTensor, matTensor_apply, finRightUnitEquiv, Matrix.one_apply]

/-- Splitting `X^{⊗ (a + b)} → X^{⊗ a} ⊗ₑ X^{⊗ b}` via an exact unitary CPTP channel. -/
theorem exactConvertible_expTensorPow_add {m d : ℕ} (X : QuantumExperiment m d) (a : ℕ) :
    ∀ b : ℕ, ExactConvertible (expTensorPow X (a + b)) (expTensorPow X a ⊗ₑ expTensorPow X b)
  | 0 => exactConvertible_expTensor_unit_right (expTensorPow X a)
  | b + 1 =>
    ((exactConvertible_expTensorPow_add X a b).tensor (ExactConvertible.refl X)).trans
      (exactConvertible_expTensor_assoc (expTensorPow X a) (expTensorPow X b) X)

/-- Joining `X^{⊗ a} ⊗ₑ X^{⊗ b} → X^{⊗ (a + b)}` via an exact unitary CPTP channel. -/
theorem exactConvertible_expTensorPow_add_symm {m d : ℕ} (X : QuantumExperiment m d) (a : ℕ) :
    ∀ b : ℕ, ExactConvertible (expTensorPow X a ⊗ₑ expTensorPow X b) (expTensorPow X (a + b))
  | 0 => exactConvertible_expTensor_unit_right_symm (expTensorPow X a)
  | b + 1 =>
    (exactConvertible_expTensor_assoc_symm (expTensorPow X a) (expTensorPow X b) X).trans
      ((exactConvertible_expTensorPow_add_symm X a b).tensor (ExactConvertible.refl X))

/-- Flattening `(X^{⊗ q})^{⊗ k} → X^{⊗ (q * k)}` via an exact unitary CPTP channel. -/
theorem exactConvertible_expTensorPow_mul {m d : ℕ} (X : QuantumExperiment m d) (q : ℕ) :
    ∀ k : ℕ, ExactConvertible (expTensorPow (expTensorPow X q) k) (expTensorPow X (q * k))
  | 0 => ExactConvertible.refl _
  | k + 1 =>
    ((exactConvertible_expTensorPow_mul X q k).tensor
      (ExactConvertible.refl (expTensorPow X q))).trans
      (exactConvertible_expTensorPow_add_symm X (q * k) q)

/-- Grouping `X^{⊗ (q * k)} → (X^{⊗ q})^{⊗ k}` via an exact unitary CPTP channel. -/
theorem exactConvertible_expTensorPow_mul_symm {m d : ℕ} (X : QuantumExperiment m d) (q : ℕ) :
    ∀ k : ℕ, ExactConvertible (expTensorPow X (q * k)) (expTensorPow (expTensorPow X q) k)
  | 0 => ExactConvertible.refl _
  | k + 1 =>
    (exactConvertible_expTensorPow_add X (q * k) q).trans
      ((exactConvertible_expTensorPow_mul_symm X q k).tensor
        (ExactConvertible.refl (expTensorPow X q)))

/-- Equality congruence for tensor powers `n₁ = n₂ → ExactConvertible (X^{⊗ n₁}) (X^{⊗ n₂})`. -/
lemma exactConvertible_expTensorPow_congr {m d : ℕ} (X : QuantumExperiment m d)
    {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    ExactConvertible (expTensorPow X n₁) (expTensorPow X n₂) := by
  subst h
  exact ExactConvertible.refl _

/-- Partial-trace discarding of right tensor factor for valid experiments: `X ⊗ₑ Y → X`. -/
lemma exactConvertible_discardRight {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) {Y : QuantumExperiment m d₂} (hY : IsValidExperiment Y) :
    ExactConvertible (X ⊗ₑ Y) X := by
  refine ⟨CPTPMap.discardRight d₁ d₂, fun s => ?_⟩
  rw [expTensor, CPTPMap.discardRight_apply_matTensor, (hY s).2, one_smul]

/-- Monotonicity of copy count for valid experiments: `a ≤ b → ExactConvertible (X^{⊗ b}) (X^{⊗ a})`. -/
theorem exactConvertible_discard_tensorPow {m d : ℕ}
    {X : QuantumExperiment m d} (hX : IsValidExperiment X) {a b : ℕ} (hab : a ≤ b) :
    ExactConvertible (expTensorPow X b) (expTensorPow X a) := by
  have heq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  exact (exactConvertible_expTensorPow_congr X heq).trans <|
    (exactConvertible_expTensorPow_add X a (b - a)).trans <|
      exactConvertible_discardRight (expTensorPow X a) (hX.expTensorPow (b - a))

end QuantumReversibility
