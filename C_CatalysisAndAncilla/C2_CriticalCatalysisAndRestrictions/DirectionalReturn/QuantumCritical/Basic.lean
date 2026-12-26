module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Quantum Critical Decoupling & FMVW Composite Testing Foundation (`QuantumCritical/Basic.lean`)

This module establishes the foundational definitions and combinators for:
1. Hermitian, Positive Semidefinite (`IsPSD`), Strictly Positive Definite (`IsPD`),
   and trace-one Density Matrices (`IsDensityMatrix`, `IsFaithfulState`) on `Matrix (Fin d) (Fin d) ℂ`,
   bridged with Mathlib's `Matrix.PosSemidef` and `Matrix.PosDef`, plus strict diagonal dominance;
2. Finite-Kraus Completely Positive Trace-Preserving quantum channels (`CPTPMap d₁ d₂`),
   including composition, Kronecker tensor products, tensor powers, permutation isomorphisms,
   convex combinations, and partial-trace discarding channels;
3. `h`-hypothesis quantum statistical experiments (`Experiment h d`), irreducibility
   (trivial joint commutant `IsIrreducibleExperiment`), exact unassisted yield (`IsExactMaxYield`),
   and independent-return catalytic convertibility (`CatalyticConvertibleWith`,
   `FaithfulCatalyticConvertible`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder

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

lemma vecQuad_im_zero_of_hermitian {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (v : Fin d → ℂ) :
    (vecQuad ρ v).im = 0 := by
  have hstar : star (vecQuad ρ v) = vecQuad ρ v := by
    unfold vecQuad
    simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij := congrFun (congrFun hρ.eq j) i
    simp only [conjTranspose_apply] at hij
    rw [← hij]
    ring
  have him := congrArg Complex.im hstar
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- Positive semidefinite matrix: Hermitian with nonnegative quadratic form on `ℂ^d`. -/
def IsPSD {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (vecQuad ρ v).re

/-- Strictly positive definite matrix: Hermitian with strictly positive quadratic form on nonzero vectors. -/
def IsPD {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ v : Fin d → ℂ, v ≠ 0 → 0 < (vecQuad ρ v).re

/-- Exact equivalence between `IsPSD` and Mathlib's `Matrix.PosSemidef`. -/
lemma isPSD_iff_posSemidef {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsPSD ρ ↔ ρ.PosSemidef := by
  rw [IsPSD, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH => ⟨fun h v => ?_, fun h v => (Complex.nonneg_iff.mp (h v)).1⟩
  rw [Complex.nonneg_iff]
  exact ⟨h v, (vecQuad_im_zero_of_hermitian hH v).symm⟩

/-- Exact equivalence between `IsPD` and Mathlib's `Matrix.PosDef`. -/
lemma isPD_iff_posDef {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsPD ρ ↔ ρ.PosDef := by
  rw [IsPD, Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH =>
    ⟨fun h v hv => ?_, fun h v hv => (Complex.pos_iff.mp (h hv)).1⟩
  rw [Complex.pos_iff]
  exact ⟨h v hv, (vecQuad_im_zero_of_hermitian hH v).symm⟩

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

lemma IsPD.add_isPSD {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (hB : IsPSD B) : IsPD (A + B) := by
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  rw [vecQuad_add, Complex.add_re]
  exact add_pos_of_pos_of_nonneg (hA.2 v hv) (hB.2 v)

lemma IsPSD.smul_real {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) : IsPSD ((c : ℂ) • A) := by
  refine ⟨?_, fun v => ?_⟩
  · simp only [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [vecQuad_smul_real]
    exact mul_nonneg hc (hA.2 v)

lemma IsPD.smul_real {d : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) : IsPD ((c : ℂ) • A) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [vecQuad_smul_real]
    exact mul_pos hc (hA.2 v hv)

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

lemma IsPD.conj_of_ker_trivial {d₁ d₂ : ℕ} {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : IsPD ρ)
    (M : Matrix (Fin d₂) (Fin d₁) ℂ) (hker : ∀ v : Fin d₂ → ℂ, Mᴴ *ᵥ v = 0 → v = 0) :
    IsPD (M * ρ * Mᴴ) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, hρ.1.eq]
  · rw [vecQuad_conj]
    exact hρ.2 (Mᴴ *ᵥ v) (fun h0 => hv (hker v h0))

/-- Strictly diagonally dominant Hermitian matrix is strictly positive definite (`IsPD`). -/
lemma isPD_of_strictDiagDom {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hH : A.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ i : Fin d, δ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ (A i i).re) :
    IsPD A := by
  refine ⟨hH, fun v hv => ?_⟩
  have ⟨i₀, hi₀⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
  have hpos_v : 0 < ∑ i : Fin d, ‖v i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg ‖v i‖)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hquad_ge : δ * (∑ i : Fin d, ‖v i‖ ^ 2) ≤ (vecQuad A v).re := by
    have hexpand : (vecQuad A v).re =
        (∑ i : Fin d, (A i i).re * ‖v i‖ ^ 2) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (star (v i) * (A i j * v j)).re := by
      unfold vecQuad
      simp only [mulVec, dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      have hre : star (v i) * (A i i * v i) = (A i i) * (star (v i) * v i) := by ring
      rw [hre]
      have hnorm : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hoff_bound :
        -(∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2) ≤
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (star (v i) * (A i j * v j)).re := by
      have hpt : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
          -(‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2)) ≤ (star (v i) * (A i j * v j)).re := by
        intro i j _
        have h0 : |((star (v i) * (A i j * v j))).re| ≤ ‖star (v i) * (A i j * v j)‖ :=
          Complex.abs_re_le_norm (star (v i) * (A i j * v j))
        have h1 : -(‖star (v i) * (A i j * v j)‖) ≤ (star (v i) * (A i j * v j)).re :=
          neg_le.mp (le_trans (neg_le_abs _) h0)
        have h2 : ‖star (v i) * (A i j * v j)‖ = ‖A i j‖ * (‖v i‖ * ‖v j‖) := by
          simp only [norm_mul, norm_star]; ring
        have h3 : ‖v i‖ * ‖v j‖ ≤ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
          linarith [sq_nonneg (‖v i‖ - ‖v j‖)]
        have h4 : ‖A i j‖ * (‖v i‖ * ‖v j‖) ≤ ‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        linarith
      have hsum1 : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            -(‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2)) ≤
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (star (v i) * (A i j * v j)).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpt i j hj
      have hsymm : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            ‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2)) =
          ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 := by
        have hhalf1 : ∀ i : Fin d, (∑ j ∈ Finset.univ.erase i,
            ‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2)) =
            (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ ^ 2) / 2 +
            (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ 2) / 2 := by
          intro i
          rw [← add_div, ← Finset.sum_add_distrib]
          have hdiv : (∑ j ∈ Finset.univ.erase i, (‖A i j‖ * ‖v i‖ ^ 2 + ‖A i j‖ * ‖v j‖ ^ 2)) / 2 =
              ∑ j ∈ Finset.univ.erase i, (‖A i j‖ * ‖v i‖ ^ 2 + ‖A i j‖ * ‖v j‖ ^ 2) / 2 :=
            Finset.sum_div _ _ _
          rw [hdiv]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hhalf1, Finset.sum_add_distrib, ← Finset.sum_div]
        have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ 2) =
            ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ ^ 2 := by
          have h0 : ∀ i : Fin d, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ 2) =
              ∑ j : Fin d, (if j = i then 0 else ‖A i j‖ * ‖v j‖ ^ 2) := by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => by
              simp [Finset.ne_of_mem_erase hj]
          have h0' : ∀ j : Fin d, (∑ i ∈ Finset.univ.erase j, ‖A j i‖ * ‖v j‖ ^ 2) =
              ∑ i : Fin d, (if i = j then 0 else ‖A j i‖ * ‖v j‖ ^ 2) := by
            intro j
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi => by
              simp [Finset.ne_of_mem_erase hi]
          simp_rw [h0]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h0']
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnorm_sym : ‖A i j‖ = ‖A j i‖ := by
            have hij := congrFun (congrFun hH.eq j) i
            simp only [conjTranspose_apply] at hij
            rw [← hij, norm_star]
          by_cases hij : j = i
          · subst hij; simp
          · have hji : i ≠ j := fun h => hij h.symm
            simp [hij, hji, hnorm_sym]
        rw [hswap]
        have hfactor : ∀ i : Fin d,
            (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ ^ 2) =
            (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 := fun i => (Finset.sum_mul _ _ _).symm
        simp_rw [hfactor]
        linarith
      have hneg_sum : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            -(‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2))) =
          -(∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            ‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2)) := by
        simp_rw [Finset.sum_neg_distrib]
      rw [hneg_sum, hsymm] at hsum1
      exact hsum1
    rw [hexpand, Finset.mul_sum]
    have hdiag : ∑ i : Fin d, δ * ‖v i‖ ^ 2 +
        ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 ≤
        ∑ i : Fin d, (A i i).re * ‖v i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
    linarith
  exact lt_of_lt_of_le (mul_pos hδ hpos_v) hquad_ge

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

lemma LoewnerLE.conj {d₁ d₂ : ℕ} {A B : Matrix (Fin d₁) (Fin d₁) ℂ}
    (h : A ≼ₗ B) (M : Matrix (Fin d₂) (Fin d₁) ℂ) :
    M * A * Mᴴ ≼ₗ M * B * Mᴴ := by
  have hsub : M * B * Mᴴ - M * A * Mᴴ = M * (B - A) * Mᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [LoewnerLE, hsub]
  exact IsPSD.conj h M

/-! ## 2. Physical CPTP Channels and Channel Combinators -/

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

/-- Unitary / permutation equivalence channel induced by `e : Fin d₁ ≃ Fin d₂`. -/
def CPTPMap.ofEquiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : CPTPMap d₁ d₂ where
  r := 1
  K := fun _ => Matrix.of fun i j => if e j = i then 1 else 0
  trace_preserving := by
    rw [Fin.sum_univ_one]
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro c _ hc
        have hne : e a ≠ c := fun h => hc h.symm
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hca : e a = c
      · have hcb : e b ≠ c := fun h => hab (e.injective (hca.trans h.symm))
        simp [hca, hcb]
      · simp [hca]

lemma CPTPMap.ofEquiv_apply {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (CPTPMap.ofEquiv e).apply ρ = Matrix.of (fun i j => ρ (e.symm i) (e.symm j)) := by
  unfold CPTPMap.apply CPTPMap.ofEquiv
  dsimp only
  rw [Fin.sum_univ_one]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · have hej : e (e.symm j) = j := e.apply_symm_apply j
    simp only [hej, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp [e.apply_symm_apply]
    · intro k _ hk
      have hne : e k ≠ i := fun h => hk (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro k _ hk
    have hne : e k ≠ j := fun h => hk (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Convex combination `(1 - p) Φ₁ + p Φ₂` of two CPTP channels for `0 ≤ p ≤ 1`. -/
def CPTPMap.convexComb {d₁ d₂ : ℕ} (Φ₁ Φ₂ : CPTPMap d₁ d₂)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : CPTPMap d₁ d₂ where
  r := Φ₁.r + Φ₂.r
  K := Fin.append
    (fun k₁ => (Real.sqrt (1 - p) : ℂ) • Φ₁.K k₁)
    (fun k₂ => (Real.sqrt p : ℂ) • Φ₂.K k₂)
  trace_preserving := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Finset.smul_sum, Φ₁.trace_preserving, Φ₂.trace_preserving]
    have h1 : ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) = ((1 - p : ℝ) : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (sub_nonneg.mpr hp₁)
    have h2 : ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) = (p : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hp₀
    rw [h1, h2, ← add_smul]
    have h3 : ((1 - p : ℝ) : ℂ) + (p : ℂ) = 1 := by push_cast; ring
    rw [h3, one_smul]

lemma CPTPMap.convexComb_apply {d₁ d₂ : ℕ} (Φ₁ Φ₂ : CPTPMap d₁ d₂)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (CPTPMap.convexComb Φ₁ Φ₂ p hp₀ hp₁).apply ρ =
      ((1 - p : ℝ) : ℂ) • Φ₁.apply ρ + (p : ℂ) • Φ₂.apply ρ := by
  unfold CPTPMap.apply CPTPMap.convexComb
  dsimp only
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum]
  have h1 : ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) = ((1 - p : ℝ) : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (sub_nonneg.mpr hp₁)
  have h2 : ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) = (p : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hp₀
  rw [h1, h2]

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

/-! ## 3. Flattened Kronecker Tensor Products and Partial Trace -/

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

lemma matTensor_sub_left {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ - A₂) ⊗ₘ B = (A₁ ⊗ₘ B) - (A₂ ⊗ₘ B) := by
  ext p q; simp [matTensor_apply, sub_mul]

lemma matTensor_sub_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (B₁ - B₂) = (A ⊗ₘ B₁) - (A ⊗ₘ B₂) := by
  ext p q; simp [matTensor_apply, mul_sub]

lemma matTensor_smul_left {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (c • A) ⊗ₘ B = c • (A ⊗ₘ B) := by
  ext p q; simp [matTensor_apply, mul_assoc]

lemma matTensor_smul_right {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (c • B) = c • (A ⊗ₘ B) := by
  ext p q; simp [matTensor_apply]; ring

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
  refine Finset.sum_congr rfl fun j _ => by ring

lemma matTensor_eq_rect {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ B = matTensorRect A B := rfl

lemma matTensor_mul {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (A₁ ⊗ₘ B₁) * (A₂ ⊗ₘ B₂) = (A₁ * A₂) ⊗ₘ (B₁ * B₂) :=
  matTensorRect_mul A₁ A₂ B₁ B₂

lemma matTensor_pow {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    ∀ p : ℕ, (A ⊗ₘ B) ^ p = (A ^ p) ⊗ₘ (B ^ p)
  | 0 => by simp [matTensor_one]
  | p + 1 => by rw [pow_succ, pow_succ, pow_succ, matTensor_pow A B p, matTensor_mul]

lemma matTensor_trace {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix.trace (A ⊗ₘ B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, matTensor_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma isHermitian_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₘ B).IsHermitian := by
  rw [IsHermitian, matTensor_conjTranspose, hA.eq, hB.eq]

/-- `I ⊗ B` is positive semidefinite whenever `B` is positive semidefinite. -/
lemma isPSD_one_matTensor {d₁ d₂ : ℕ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hB : IsPSD B) : IsPSD ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ B) := by
  refine ⟨isHermitian_matTensor isHermitian_one hB.1, fun v => ?_⟩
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
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hq, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hB.2 _

/-- `A ⊗ I` is positive semidefinite whenever `A` is positive semidefinite. -/
lemma isPSD_matTensor_one {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hA : IsPSD A) : IsPSD (A ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
  refine ⟨isHermitian_matTensor hA.1 isHermitian_one, fun v => ?_⟩
  have hq : vecQuad (A ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) v =
      ∑ j : Fin d₂, vecQuad A (fun i => v (finProdFinEquiv (i, j))) := by
    simp only [vecQuad, mulVec, dotProduct, matTensor_apply, Matrix.one_apply, Pi.star_apply]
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
    · intro j' _ hj'; exact Finset.sum_eq_zero fun i' _ => by simp [hj'.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hq, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hA.2 _

/-- `I ⊗ B` is strictly positive definite whenever `B` is strictly positive definite. -/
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
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hq, Complex.re_sum]
  have ⟨p, hp⟩ : ∃ p : Fin (d₁ * d₂), v p ≠ 0 := Function.ne_iff.mp hv
  let i₀ := (finProdFinEquiv.symm p).1
  let j₀ := (finProdFinEquiv.symm p).2
  have hwne : (fun j => v (finProdFinEquiv (i₀, j))) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 j₀
    simp only [i₀, j₀, Prod.mk.eta, Equiv.apply_symm_apply, Pi.zero_apply] at h1
    exact hp h1
  exact Finset.sum_pos' (fun i _ => hB.isPSD.2 _) ⟨i₀, Finset.mem_univ i₀, hB.2 _ hwne⟩

/-- `A ⊗ I` is strictly positive definite whenever `A` is strictly positive definite. -/
lemma isPD_matTensor_one {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hA : IsPD A) : IsPD (A ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by
  refine ⟨isHermitian_matTensor hA.1 isHermitian_one, fun v hv => ?_⟩
  have hq : vecQuad (A ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) v =
      ∑ j : Fin d₂, vecQuad A (fun i => v (finProdFinEquiv (i, j))) := by
    simp only [vecQuad, mulVec, dotProduct, matTensor_apply, Matrix.one_apply, Pi.star_apply]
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
    · intro j' _ hj'; exact Finset.sum_eq_zero fun i' _ => by simp [hj'.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hq, Complex.re_sum]
  have ⟨p, hp⟩ : ∃ p : Fin (d₁ * d₂), v p ≠ 0 := Function.ne_iff.mp hv
  let i₀ := (finProdFinEquiv.symm p).1
  let j₀ := (finProdFinEquiv.symm p).2
  have hwne : (fun i => v (finProdFinEquiv (i, j₀))) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i₀
    simp only [i₀, j₀, Prod.mk.eta, Equiv.apply_symm_apply, Pi.zero_apply] at h1
    exact hp h1
  exact Finset.sum_pos' (fun j _ => hA.isPSD.2 _) ⟨j₀, Finset.mem_univ j₀, hA.2 _ hwne⟩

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

/-- Partial trace channel discarding the right factor: `Tr₂ : M_{d₁ * d₂} → M_{d₁}`. -/
def CPTPMap.discardRight (d₁ d₂ : ℕ) : CPTPMap (d₁ * d₂) d₁ where
  r := d₂
  K := fun k => Matrix.of fun i p =>
    if finProdFinEquiv (i, k) = p then 1 else 0
  trace_preserving := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single (finProdFinEquiv.symm p).2]
      · rw [Finset.sum_eq_single (finProdFinEquiv.symm p).1]
        · have hp0 : finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2) = p := by
            rw [Prod.mk.eta, Equiv.apply_symm_apply]
          rw [hp0, Matrix.one_apply_eq]
          simp
        · intro i _ hi
          have hne : finProdFinEquiv (i, (finProdFinEquiv.symm p).2) ≠ p := by
            intro h
            have h1 := congrArg (fun x => (finProdFinEquiv.symm x).1) h
            simp only [Equiv.symm_apply_apply] at h1
            exact hi h1
          split_ifs with h1
          · exact False.elim (hne h1)
          · simp
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro k _ hk
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : finProdFinEquiv (i, k) ≠ p := by
          intro h
          have h2 := congrArg (fun x => (finProdFinEquiv.symm x).2) h
          simp only [Equiv.symm_apply_apply] at h2
          exact hk h2
        split_ifs with h1
        · exact False.elim (hne h1)
        · simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hp hq
      · exact False.elim (hpq (hp.symm.trans hq))
      · simp
      · simp
      · simp

lemma CPTPMap.discardRight_apply (d₁ d₂ : ℕ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (CPTPMap.discardRight d₁ d₂).apply (A ⊗ₘ B) = (Matrix.trace B) • A := by
  unfold CPTPMap.apply CPTPMap.discardRight
  dsimp only
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    matTensor_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (j, k))]
  · split_ifs with hj0
    · rw [star_one, mul_one]
      rw [Finset.sum_eq_single (finProdFinEquiv (i, k))]
      · split_ifs with hi0
        · simp only [Equiv.symm_apply_apply]; ring
        · exact False.elim (hi0 rfl)
      · intro p _ hp
        split_ifs with hp0
        · exact False.elim (hp hp0.symm)
        · simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · exact False.elim (hj0 rfl)
  · intro q _ hq
    split_ifs with hq0
    · exact False.elim (hq hq0.symm)
    · simp
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Complete trace-out channel `Tr : M_d → M_1` preparing the unique 1D state `1`. -/
def CPTPMap.discardAll (d : ℕ) : CPTPMap d 1 where
  r := d
  K := fun k => Matrix.of fun _ j => if k = j then 1 else 0
  trace_preserving := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Fin.sum_univ_one]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

lemma CPTPMap.discardAll_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (CPTPMap.discardAll d).apply ρ = (Matrix.trace ρ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  unfold CPTPMap.apply CPTPMap.discardAll
  dsimp only
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro l _ hl; simp [hl.symm]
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

lemma matTensorPow_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, matTensorPow A n * matTensorPow B n = matTensorPow (A * B) n
  | 0 => by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
    simp
  | n + 1 => by
    change (matTensorPow A n ⊗ₘ A) * (matTensorPow B n ⊗ₘ B) =
      matTensorPow (A * B) n ⊗ₘ (A * B)
    rw [matTensor_mul, matTensorPow_mul A B n]

lemma matTensorPow_one {d : ℕ} :
    ∀ n : ℕ, matTensorPow (1 : Matrix (Fin d) (Fin d) ℂ) n = 1
  | 0 => rfl
  | n + 1 => by
    change matTensorPow (1 : Matrix (Fin d) (Fin d) ℂ) n ⊗ₘ (1 : Matrix (Fin d) (Fin d) ℂ) =
      (1 : Matrix (Fin (d ^ n * d)) (Fin (d ^ n * d)) ℂ)
    rw [matTensorPow_one n, matTensor_one]

lemma matTensorPow_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ∀ p : ℕ, (matTensorPow A n) ^ p = matTensorPow (A ^ p) n
  | 0 => by rw [pow_zero, pow_zero, matTensorPow_one]
  | p + 1 => by
    rw [pow_succ, pow_succ, matTensorPow_pow A n p, matTensorPow_mul]

/-! ## 4. Quantum Statistical Experiments, Irreducibility, Yield, and Catalysis -/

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

/-- Irreducible quantum statistical experiment: the joint commutant of `{X i}` consists solely of scalars. -/
def IsIrreducibleExperiment {h d : ℕ} (X : Experiment h d) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℂ, (∀ i : Fin h, A * X i = X i * A) →
    ∃ α : ℂ, A = α • (1 : Matrix (Fin d) (Fin d) ℂ)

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
  exact ⟨Φ₁.tensor Φ₂, fun i => by simp [expTensor, CPTPMap.tensor_apply, hΦ₁ i, hΦ₂ i]⟩

lemma ExactConvertible.tensorPow {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hXY : ExactConvertible X Y) (n : ℕ) :
    ExactConvertible (expTensorPow X n) (expTensorPow Y n) := by
  rcases hXY with ⟨Φ, hΦ⟩
  exact ⟨Φ.tensorPow n, fun i => by simp [expTensorPow, CPTPMap.tensorPow_apply, hΦ i]⟩

/-- Discarding the right tensor factor when it is a trace-one valid experiment. -/
lemma exactConvertible_discardRight {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) {Y : Experiment h d₂} (hY : IsValidExperiment Y) :
    ExactConvertible (X ⊗ₑ Y) X := by
  refine ⟨CPTPMap.discardRight d₁ d₂, fun i => ?_⟩
  simp only [expTensor, CPTPMap.discardRight_apply, (hY i).2, one_smul]

/-- Discarding any valid experiment into the 0-th tensor power `Y^{⊗ 0} = 1`. -/
lemma exactConvertible_to_zero_pow {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} (hX : IsValidExperiment X) (Y : Experiment h d₂) :
    ExactConvertible X (expTensorPow Y 0) := by
  refine ⟨CPTPMap.discardAll d₁, fun i => ?_⟩
  change (CPTPMap.discardAll d₁).apply (X i) = (1 : Matrix (Fin 1) (Fin 1) ℂ)
  rw [CPTPMap.discardAll_apply, (hX i).2, one_smul]

lemma isValidExperiment_tensor {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y) :
    IsValidExperiment (X ⊗ₑ Y) := by
  intro i
  refine ⟨?_, ?_⟩
  · have hXpos : (X i).PosSemidef := (isPSD_iff_posSemidef _).mp (hX i).1
    have hU := hXpos.1.spectral_theorem
    let U : Matrix (Fin d₁) (Fin d₁) ℂ := hXpos.1.eigenvectorUnitary
    let Sx : Matrix (Fin d₁) (Fin d₁) ℂ :=
      U * Matrix.diagonal (fun k => (Real.sqrt (hXpos.1.eigenvalues k) : ℂ)) * Uᴴ
    have hSxH : Sx.IsHermitian := by
      simp only [Sx, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
        diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2
      refine congrArg Matrix.diagonal (funext fun k => ?_)
      simp
    have hUstarU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        (Unitary.mem_iff.mp hXpos.1.eigenvectorUnitary.2).1
    have hSx2 : Sx * Sx = X i := by
      calc Sx * Sx
          = U * (Matrix.diagonal (fun k => (Real.sqrt (hXpos.1.eigenvalues k) : ℂ)) *
              (Uᴴ * U) *
              Matrix.diagonal (fun k => (Real.sqrt (hXpos.1.eigenvalues k) : ℂ))) * Uᴴ := by
            simp only [Sx, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => ((hXpos.1.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
            rw [hUstarU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
            refine congrArg Matrix.diagonal (funext fun k => ?_)
            norm_cast
            exact Real.mul_self_sqrt (hXpos.eigenvalues_nonneg k)
        _ = X i := by
            simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
              using hU.symm
    have hfactor : (X ⊗ₑ Y) i =
        (Sx ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₘ Y i) *
        (Sx ⊗ₘ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ := by
      dsimp only [expTensor]
      rw [matTensor_conjTranspose, hSxH.eq, conjTranspose_one,
          matTensor_mul, matTensor_mul]
      simp [hSx2]
    rw [hfactor]
    exact (isPSD_one_matTensor (hY i).1).conj _
  · simp [expTensor, matTensor_trace, (hX i).2, (hY i).2]

lemma isValidExperiment_tensorPow {h d : ℕ}
    {X : Experiment h d} (hX : IsValidExperiment X) :
    ∀ n : ℕ, IsValidExperiment (expTensorPow X n)
  | 0 => fun _ => by
      change IsDensityMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)
      exact ⟨isPSD_one 1, by simp [Matrix.trace]⟩
  | n + 1 => isValidExperiment_tensor (isValidExperiment_tensorPow hX n) hX

/-- Monotonicity of target yield: if `Y` is valid and `m' ≤ m`, then `Y^{⊗ m} → Y^{⊗ m'}`. -/
lemma exactConvertible_tensorPow_le {h d : ℕ}
    {Y : Experiment h d} (hY : IsValidExperiment Y) :
    ∀ {m' m : ℕ}, m' ≤ m → ExactConvertible (expTensorPow Y m) (expTensorPow Y m') := by
  intro m' m hle
  induction hle with
  | refl => exact ExactConvertible.refl _
  | @step k hle' ih =>
    exact ExactConvertible.trans
      (exactConvertible_discardRight (expTensorPow Y k) hY) ih

/-- Tensor associativity isomorphism `(X ⊗ₑ Y) ⊗ₑ Z → X ⊗ₑ (Y ⊗ₑ Z)`. -/
def tensorAssocEquiv (d₁ d₂ d₃ : ℕ) : Fin ((d₁ * d₂) * d₃) ≃ Fin (d₁ * (d₂ * d₃)) :=
  finProdFinEquiv.symm.trans
    (((Equiv.prodCongrLeft fun _ => finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _)).trans
      ((Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv))

lemma exactConvertible_assoc_right {h d₁ d₂ d₃ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) (Z : Experiment h d₃) :
    ExactConvertible ((X ⊗ₑ Y) ⊗ₑ Z) (X ⊗ₑ (Y ⊗ₑ Z)) := by
  refine ⟨CPTPMap.ofEquiv (tensorAssocEquiv d₁ d₂ d₃), fun i => ?_⟩
  ext p q
  rw [CPTPMap.ofEquiv_apply]
  dsimp only [Matrix.of_apply, expTensor, matTensor_apply, tensorAssocEquiv,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongrRight, Equiv.prodCongrLeft,
    Equiv.coe_fn_symm_mk]
  simp only [Equiv.prodAssoc_symm_apply, Equiv.symm_apply_apply]
  ring

lemma exactConvertible_assoc_left {h d₁ d₂ d₃ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) (Z : Experiment h d₃) :
    ExactConvertible (X ⊗ₑ (Y ⊗ₑ Z)) ((X ⊗ₑ Y) ⊗ₑ Z) := by
  refine ⟨CPTPMap.ofEquiv (tensorAssocEquiv d₁ d₂ d₃).symm, fun i => ?_⟩
  ext p q
  rw [CPTPMap.ofEquiv_apply]
  dsimp only [Matrix.of_apply, expTensor, matTensor_apply, Equiv.symm_symm,
    tensorAssocEquiv, Equiv.trans_apply, Equiv.prodCongrRight, Equiv.prodCongrLeft,
    Equiv.coe_fn_mk]
  simp only [Equiv.prodAssoc_apply, Equiv.symm_apply_apply]
  ring

/-- Tensor commutativity isomorphism `X ⊗ₑ Y → Y ⊗ₑ X`. -/
def tensorCommEquiv (d₁ d₂ : ℕ) : Fin (d₁ * d₂) ≃ Fin (d₂ * d₁) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

lemma exactConvertible_comm {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) :
    ExactConvertible (X ⊗ₑ Y) (Y ⊗ₑ X) := by
  refine ⟨CPTPMap.ofEquiv (tensorCommEquiv d₁ d₂), fun i => ?_⟩
  ext p q
  rw [CPTPMap.ofEquiv_apply]
  dsimp only [Matrix.of_apply, expTensor, matTensor_apply, tensorCommEquiv,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_symm, Equiv.prodComm_apply]
  simp only [Equiv.symm_apply_apply, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Exact catalytic convertibility using a specific independent-return catalyst `C`. -/
def CatalyticConvertibleWith {h d₁ d₂ d_c : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) (C : Experiment h d_c) : Prop :=
  ExactConvertible (X ⊗ₑ C) (Y ⊗ₑ C)

/-- Exact catalytic convertibility using some finite-dimensional faithful quantum catalyst. -/
def FaithfulCatalyticConvertible {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) : Prop :=
  ∃ (d_c : ℕ) (C : Experiment h d_c),
    0 < d_c ∧ IsFaithfulExperiment C ∧ CatalyticConvertibleWith X Y C

/-- Iterated single-copy catalysis yields `n`-copy exact catalysis `X^{⊗ n} ⊗ C → Y^{⊗ n} ⊗ C` for all `n`! -/
theorem catalyticConvertibleWith_tensorPow {h d₁ d₂ d_c : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} {C : Experiment h d_c}
    (hcat : CatalyticConvertibleWith X Y C) :
    ∀ n : ℕ, CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) C
  | 0 => ExactConvertible.refl _
  | n + 1 => by
    -- (X^n ⊗ X) ⊗ C → X^n ⊗ (X ⊗ C) → X^n ⊗ (Y ⊗ C) → (X^n ⊗ Y) ⊗ C
    -- → (X^n ⊗ C) ⊗ Y → (Y^n ⊗ C) ⊗ Y → (Y^n ⊗ Y) ⊗ C!
    have ih := catalyticConvertibleWith_tensorPow hcat n
    have s1 : ExactConvertible ((expTensorPow X n ⊗ₑ X) ⊗ₑ C) (expTensorPow X n ⊗ₑ (X ⊗ₑ C)) :=
      exactConvertible_assoc_right _ _ _
    have s2 : ExactConvertible (expTensorPow X n ⊗ₑ (X ⊗ₑ C)) (expTensorPow X n ⊗ₑ (Y ⊗ₑ C)) :=
      (ExactConvertible.refl _).tensor hcat
    have s3 : ExactConvertible (expTensorPow X n ⊗ₑ (Y ⊗ₑ C)) (expTensorPow X n ⊗ₑ (C ⊗ₑ Y)) :=
      (ExactConvertible.refl _).tensor (exactConvertible_comm Y C)
    have s4 : ExactConvertible (expTensorPow X n ⊗ₑ (C ⊗ₑ Y)) ((expTensorPow X n ⊗ₑ C) ⊗ₑ Y) :=
      exactConvertible_assoc_left _ _ _
    have s5 : ExactConvertible ((expTensorPow X n ⊗ₑ C) ⊗ₑ Y) ((expTensorPow Y n ⊗ₑ C) ⊗ₑ Y) :=
      ih.tensor (ExactConvertible.refl Y)
    have s6 : ExactConvertible ((expTensorPow Y n ⊗ₑ C) ⊗ₑ Y) (expTensorPow Y n ⊗ₑ (C ⊗ₑ Y)) :=
      exactConvertible_assoc_right _ _ _
    have s7 : ExactConvertible (expTensorPow Y n ⊗ₑ (C ⊗ₑ Y)) (expTensorPow Y n ⊗ₑ (Y ⊗ₑ C)) :=
      (ExactConvertible.refl _).tensor (exactConvertible_comm C Y)
    have s8 : ExactConvertible (expTensorPow Y n ⊗ₑ (Y ⊗ₑ C)) ((expTensorPow Y n ⊗ₑ Y) ⊗ₑ C) :=
      exactConvertible_assoc_left _ _ _
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))

/-- One-copy seed + single-copy catalysis yields `X^{⊗ n} → Y^{⊗ (n - 1)}` for every `n ≥ 1`! -/
theorem exactConvertible_pred_of_seed_and_catalytic {h d₁ d₂ d_c : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} {C : Experiment h d_c}
    (hC : IsValidExperiment C)
    (hseed : ExactConvertible X C)
    (hcat : CatalyticConvertibleWith X Y C) :
    ∀ n : ℕ, 1 ≤ n → ExactConvertible (expTensorPow X n) (expTensorPow Y (n - 1)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel]
  -- X^{m+1} = X^m ⊗ X → X^m ⊗ C → Y^m ⊗ C → Y^m
  have s1 : ExactConvertible (expTensorPow X m ⊗ₑ X) (expTensorPow X m ⊗ₑ C) :=
    (ExactConvertible.refl _).tensor hseed
  have s2 : ExactConvertible (expTensorPow X m ⊗ₑ C) (expTensorPow Y m ⊗ₑ C) :=
    catalyticConvertibleWith_tensorPow hcat m
  have s3 : ExactConvertible (expTensorPow Y m ⊗ₑ C) (expTensorPow Y m) :=
    exactConvertible_discardRight _ hC
  exact s1.trans (s2.trans s3)

/-- Predicate stating that `m` is the exact optimal unassisted yield `M(X, Y; n) = m`:
    `n` copies of `X` convert to `m` copies of `Y`, and CANNOT convert to `m'` copies for any `m' > m`. -/
def IsExactMaxYield {h d₁ d₂ : ℕ} (X : Experiment h d₁) (Y : Experiment h d₂)
    (n m : ℕ) : Prop :=
  ExactConvertible (expTensorPow X n) (expTensorPow Y m) ∧
    ∀ m' : ℕ, m < m' → ¬ ExactConvertible (expTensorPow X n) (expTensorPow Y m')

lemma isExactMaxYield_pred_of_no_equal_block {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂} (hY : IsValidExperiment Y)
    {n : ℕ} (hn : 1 ≤ n)
    (hach : ExactConvertible (expTensorPow X n) (expTensorPow Y (n - 1)))
    (hno : ¬ ExactConvertible (expTensorPow X n) (expTensorPow Y n)) :
    IsExactMaxYield X Y n (n - 1) := by
  refine ⟨hach, fun m' hm' hconv => hno ?_⟩
  have hle : n ≤ m' := by omega
  exact hconv.trans (exactConvertible_tensorPow_le hY hle)

end QuantumCritical
