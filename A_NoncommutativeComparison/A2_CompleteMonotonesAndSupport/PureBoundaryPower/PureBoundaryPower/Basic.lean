import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder

/-!
# Spectral Functional Calculus and Operator Geometric Mean Foundations

This file develops the core matrix functional calculus infrastructure on `Matrix (Fin d) (Fin d) ℂ`
used throughout the library:
- Unit vectors, rank-one pure state projections, and spectral probability weights for quadratic forms;
- Hermitian and positive-definite real powers `matRpow`, matrix logarithm `matLog`, and matrix
  exponential `matExp`;
- Polar unitary conjugation, Kubo-Ando weighted operator geometric mean `opGeomMean` and its
  inversion and symmetry identities;
- Weyl eigenvalue monotonicity (`eigenvalues₀_mono`) and trace monotonicity for monotone spectral
  functions.
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Topology
open Matrix Unitary

namespace PureBoundaryPower

/-! ### Unit vectors, pure projections, and quadratic forms -/

/-- A vector `v : Fin d → ℂ` is a unit vector if `vᴴ v = 1`. -/
def IsUnitVec {d : ℕ} (v : Fin d → ℂ) : Prop :=
  star v ⬝ᵥ v = 1

/-- The rank-one pure-state projection `v vᴴ` associated with `v : Fin d → ℂ`. -/
def pureProj {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec v (star v)

/-- The real part of the quadratic form `vᴴ A v`. For Hermitian `A`, `vᴴ A v` is purely real. -/
def quadForm {d : ℕ} (v : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

/-- Real part of the matrix trace `Re(Tr A)`. -/
def realTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace A).re

/-- Real spectral power `A ^ p` of a matrix via the unital continuous functional calculus. -/
def matRpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (p : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  CFC.rpow A p

/-- Operator logarithm `log A` via the continuous functional calculus. -/
def matLog {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  CFC.log A

/-- Matrix exponential `exp A` on `Matrix (Fin d) (Fin d) ℂ`. -/
def matExp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp A

/-- The Kubo-Ando weighted operator geometric mean
`P #_θ T = P^(1/2) (P^(-1/2) T P^(-1/2))^θ P^(1/2)`. -/
def opGeomMean {d : ℕ} (P T : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  matRpow P (1 / 2) * matRpow (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) θ *
    matRpow P (1 / 2)

lemma star_dotProduct_self_eq_sum_norm_sq {d : ℕ} (v : Fin d → ℂ) :
    star v ⬝ᵥ v = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  norm_cast

lemma IsUnitVec.sum_norm_sq {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) :
    ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
  have h := congrArg Complex.re hv
  rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re] at h
  exact h

lemma IsUnitVec.ne_zero {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) : v ≠ 0 := by
  intro h
  rw [IsUnitVec, h] at hv
  simp at hv

lemma IsUnitVec.d_pos {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) : 0 < d := by
  by_contra h
  have hd : d = 0 := Nat.eq_zero_of_not_pos h
  subst hd
  have hs := hv.sum_norm_sq
  simp at hs

lemma pureProj_apply {d : ℕ} (v : Fin d → ℂ) (i j : Fin d) :
    pureProj v i j = v i * star (v j) := rfl

lemma pureProj_isHermitian {d : ℕ} (v : Fin d → ℂ) : (pureProj v).IsHermitian := by
  ext i j
  simp [pureProj_apply, mul_comm]

lemma pureProj_mulVec {d : ℕ} (v w : Fin d → ℂ) :
    pureProj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [pureProj, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma pureProj_posSemidef {d : ℕ} (v : Fin d → ℂ) : (pureProj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨pureProj_isHermitian v, fun x => ?_⟩
  rw [pureProj_mulVec]
  have h1 : star x ⬝ᵥ ((star v ⬝ᵥ x) • v) = (star v ⬝ᵥ x) * (star x ⬝ᵥ v) := by
    simp [dotProduct_smul, smul_eq_mul]
  have h2 : star x ⬝ᵥ v = star (star v ⬝ᵥ x) := by
    simp [dotProduct, mul_comm]
  rw [h1, h2]
  exact mul_star_self_nonneg (star v ⬝ᵥ x)

lemma pureProj_nonneg {d : ℕ} (v : Fin d → ℂ) : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ pureProj v :=
  (pureProj_posSemidef v).nonneg

lemma pureProj_trace {d : ℕ} (v : Fin d → ℂ) :
    (pureProj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, pureProj_apply, dotProduct, mul_comm]

lemma pureProj_realTrace {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) :
    realTrace (pureProj v) = 1 := by
  rw [realTrace, pureProj_trace, hv, Complex.one_re]

lemma pureProj_mul_self_general {d : ℕ} (v : Fin d → ℂ) :
    pureProj v * pureProj v = (star v ⬝ᵥ v) • pureProj v := by
  ext i j
  simp only [pureProj_apply, Matrix.mul_apply, Matrix.smul_apply, dotProduct, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pureProj_mul_self {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) :
    pureProj v * pureProj v = pureProj v := by
  rw [pureProj_mul_self_general, hv, one_smul]

lemma matrix_mul_pureProj_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    A * pureProj v * Aᴴ = pureProj (A *ᵥ v) := by
  ext i j
  simp only [pureProj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pureProj_add_smul_one_posDef {d : ℕ} (v : Fin d → ℂ) {ε : ℝ} (hε : 0 < ε) :
    (pureProj v + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have h1 : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
    have hεc : (0 : ℂ) < (ε : ℂ) := Complex.pos_iff.mpr ⟨by simpa using hε, by simp⟩
    exact Matrix.PosDef.one.smul hεc
  exact h1.posSemidef_add (pureProj_posSemidef v)

lemma quadForm_add {d : ℕ} (v : Fin d → ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    quadForm v (A + B) = quadForm v A + quadForm v B := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_sub {d : ℕ} (v : Fin d → ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    quadForm v (A - B) = quadForm v A - quadForm v B := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

lemma quadForm_smul_real {d : ℕ} (v : Fin d → ℂ) (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    quadForm v ((c : ℂ) • A) = c * quadForm v A := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul]

lemma quadForm_one {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) :
    quadForm v (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [quadForm, Matrix.one_mulVec, hv, Complex.one_re]

lemma quadForm_nonneg_of_posSemidef {d : ℕ} (v : Fin d → ℂ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : 0 ≤ quadForm v A :=
  hA.re_dotProduct_nonneg v

lemma quadForm_pos_of_posDef {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) : 0 < quadForm v A :=
  hA.re_dotProduct_pos hv.ne_zero

lemma quadForm_mono {d : ℕ} (v : Fin d → ℂ) {A B : Matrix (Fin d) (Fin d) ℂ} (hAB : A ≤ B) :
    quadForm v A ≤ quadForm v B := by
  have h := quadForm_nonneg_of_posSemidef v (Matrix.le_iff.mp hAB)
  linarith [quadForm_sub v B A]

/-! ### Spectral probability weights for quadratic forms -/

/-- Spectral weight `|(Uᴴ v)_i|²` of a vector `v` in the eigenbasis of a Hermitian matrix `A`. -/
def specWeight {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (v : Fin d → ℂ) (i : Fin d) : ℝ :=
  ‖((star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v) i‖ ^ 2

lemma specWeight_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (v : Fin d → ℂ) (i : Fin d) : 0 ≤ specWeight hA v i :=
  sq_nonneg _

lemma sum_specWeight_eq_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (v : Fin d → ℂ) :
    ∑ i : Fin d, specWeight hA v i = (star v ⬝ᵥ v).re := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let w : Fin d → ℂ := (star U) *ᵥ v
  have hw : star w ⬝ᵥ w = star v ⬝ᵥ v := by
    have h1 : star w = star v ᵥ* U := by
      simp [w, Matrix.star_mulVec, star_eq_conjTranspose]
    have hUU : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using
        (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
    calc
      star w ⬝ᵥ w = (star v ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ v) := by
        rw [h1]
        simp [w, star_eq_conjTranspose]
      _ = star v ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ v)) :=
        (Matrix.dotProduct_mulVec (star v) U (Uᴴ *ᵥ v)).symm
      _ = star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ v := by simp [hUU]
  have hsum := congrArg Complex.re (star_dotProduct_self_eq_sum_norm_sq w)
  rw [hw, Complex.ofReal_re] at hsum
  simpa [specWeight, U, w] using hsum.symm

lemma sum_specWeight_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {v : Fin d → ℂ} (hv : IsUnitVec v) :
    ∑ i : Fin d, specWeight hA v i = 1 := by
  rw [sum_specWeight_eq_re, hv, Complex.one_re]

lemma quadForm_hermitian_cfc_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (v : Fin d → ℂ) (f : ℝ → ℝ) :
    quadForm v (hA.cfc f) = ∑ i : Fin d, specWeight hA v i * f (hA.eigenvalues i) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let w : Fin d → ℂ := (star U) *ᵥ v
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (Complex.ofReal ∘ f ∘ hA.eigenvalues)
  have hcfc : hA.cfc f = U * D * star U := by
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U, D]
  have hdot : star v ⬝ᵥ ((hA.cfc f) *ᵥ v) = star w ⬝ᵥ (D *ᵥ w) := by
    rw [hcfc]
    have h1 : star v ᵥ* U = star w := by
      simp [w, Matrix.star_mulVec, star_eq_conjTranspose]
    calc
      star v ⬝ᵥ ((U * D * star U) *ᵥ v)
          = star v ⬝ᵥ (U *ᵥ ((D * star U) *ᵥ v)) := by
              rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (star v ᵥ* U) ⬝ᵥ ((D * star U) *ᵥ v) :=
            Matrix.dotProduct_mulVec (star v) U _
      _ = star w ⬝ᵥ (D *ᵥ w) := by
            rw [h1, ← Matrix.mulVec_mulVec]
  have hdiag : star w ⬝ᵥ (D *ᵥ w) =
      ((∑ i : Fin d, ‖w i‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [D, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (starRingEnd ℂ) (w i) * ((f (hA.eigenvalues i) : ℂ) * w i)
          = ((starRingEnd ℂ) (w i) * w i) * (f (hA.eigenvalues i) : ℂ) := by ring
      _ = ((‖w i‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : ℂ) := by
            rw [Complex.conj_mul']
            push_cast
            rfl
  unfold quadForm
  rw [hdot, hdiag, Complex.ofReal_re]
  rfl

lemma quadForm_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (v : Fin d → ℂ) :
    quadForm v A = ∑ i : Fin d, specWeight hA v i * hA.eigenvalues i := by
  have hA_eq : A = hA.cfc id := by
    rw [← hA.cfc_eq id]
    exact (cfc_id ℝ A hA.isSelfAdjoint).symm
  conv_lhs => rw [hA_eq]
  simpa using quadForm_hermitian_cfc_eq hA v id

/-! ### Functional calculus identities for `matRpow`, `matLog`, and `matExp` -/

lemma ringInverse_eq_inv_of_isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A) :
    Ring.inverse A = A⁻¹ := by
  obtain ⟨u, rfl⟩ := hA
  rw [Ring.inverse_unit]
  have hmul : (u : Matrix (Fin d) (Fin d) ℂ) * (↑u⁻¹ : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Units.mul_inv u
  exact (Matrix.inv_eq_right_inv hmul).symm

lemma posDef_iff_strictlyPositive {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A.PosDef ↔ IsStrictlyPositive A :=
  Matrix.isStrictlyPositive_iff_posDef.symm

lemma matRpow_eq_hermitian_cfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    (p : ℝ) : matRpow A p = hA.isHermitian.cfc (fun x => x ^ p) := by
  change A ^ p = hA.isHermitian.cfc (fun x => x ^ p)
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq]

lemma matLog_eq_hermitian_cfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matLog A = hA.cfc Real.log := by
  rw [matLog, CFC.log, hA.cfc_eq]

lemma matExp_eq_hermitian_cfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matExp A = hA.cfc Real.exp := by
  rw [matExp, ← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, hA.cfc_eq]

lemma hermitian_cfc_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (hA.cfc f).IsHermitian := by
  rw [← hA.cfc_eq]
  exact cfc_predicate f A

lemma hermitian_cfc_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 < f (hA.eigenvalues i)) : (hA.cfc f).PosDef := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) :=
    Unitary.isUnit_coe
  rw [hU.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  intro i
  simp only [Function.comp_apply]
  exact RCLike.pos_iff.mpr ⟨by simpa using hf i, by simp⟩

lemma hermitian_cfc_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 ≤ f (hA.eigenvalues i)) : (hA.cfc f).PosSemidef := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) :=
    Unitary.isUnit_coe
  rw [hU.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
  intro i
  simp only [Function.comp_apply]
  exact RCLike.nonneg_iff.mpr ⟨by simpa using hf i, by simp⟩

lemma hermitian_cfc_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hUU : star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc
    ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
      ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))
        = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
              (star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
                (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
              diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues)) *
            star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          diagonal (RCLike.ofReal ∘ (fun x => f x * g x) ∘ hA.eigenvalues) *
          star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
          rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]

lemma hermitian_cfc_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.add_mul,
    ← Matrix.mul_add, Matrix.diagonal_add]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma hermitian_cfc_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hA.cfc f = hA.cfc (fun x => c * f x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma hermitian_cfc_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => 1) = 1 := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hD : diagonal (RCLike.ofReal (K := ℂ) ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hD, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma hermitian_cfc_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun x => x) = A := by
  rw [← hA.cfc_eq]
  exact cfc_id ℝ A hA.isSelfAdjoint

lemma hermitian_cfc_congr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : Fin d, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hA.cfc f = hA.cfc g := by
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  ext i
  simp [hfg i]

lemma hermitian_cfc_comp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (g f : ℝ → ℝ) :
    cfc g (cfc f A) = cfc (g ∘ f) A := by
  have hf_cont : ContinuousOn f (spectrum ℝ A) :=
    Set.Finite.continuousOn A.finite_real_spectrum _
  have hg_cont : ContinuousOn g (f '' spectrum ℝ A) :=
    Set.Finite.continuousOn (A.finite_real_spectrum.image f) _
  exact (cfc_comp g f A hA.isSelfAdjoint hg_cont hf_cont).symm

lemma realTrace_hermitian_cfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    realTrace (hA.cfc f) = ∑ i : Fin d, f (hA.eigenvalues i) := by
  simp only [realTrace, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

lemma det_hermitian_cfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    (hA.cfc f).det = ∏ i : Fin d, (f (hA.eigenvalues i) : ℂ) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.det_mul]
  have hU : (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ).det *
      (star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)).det = 1 := by
    rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
  calc
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ).det *
        (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)).det *
        (star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)).det
        = ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ).det *
            (star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)).det) *
          (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)).det := by ring
    _ = ∏ i : Fin d, (f (hA.eigenvalues i) : ℂ) := by
          rw [hU, one_mul, Matrix.det_diagonal]
          rfl

lemma matRpow_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p : ℝ) :
    (matRpow A p).PosDef := by
  rw [matRpow_eq_hermitian_cfc hA.posSemidef]
  exact hermitian_cfc_posDef hA.isHermitian fun i => Real.rpow_pos_of_pos (hA.eigenvalues_pos i) p

lemma matRpow_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (p : ℝ) :
    (matRpow A p).PosSemidef := by
  rw [matRpow_eq_hermitian_cfc hA]
  exact hermitian_cfc_posSemidef hA.isHermitian fun i =>
    Real.rpow_nonneg (hA.eigenvalues_nonneg i) p

lemma matRpow_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (p : ℝ) :
    (matRpow A p).IsHermitian :=
  (matRpow_posSemidef hA p).isHermitian

lemma matLog_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (matLog A).IsHermitian := by
  rw [matLog_eq_hermitian_cfc hA]
  exact hermitian_cfc_isHermitian hA Real.log

lemma matExp_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (matExp A).PosDef := by
  rw [matExp_eq_hermitian_cfc hA]
  exact hermitian_cfc_posDef hA fun i => Real.exp_pos _

lemma matExp_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (matExp A).IsHermitian :=
  (matExp_posDef hA).isHermitian

lemma matRpow_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    matRpow A 0 = 1 := by
  rw [matRpow_eq_hermitian_cfc hA]
  simpa using hermitian_cfc_one hA.isHermitian

lemma matRpow_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    matRpow A 1 = A := by
  rw [matRpow_eq_hermitian_cfc hA]
  simpa using hermitian_cfc_id hA.isHermitian

lemma matRpow_two {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    matRpow A 2 = A ^ 2 := by
  change A ^ (2 : ℝ) = A ^ (2 : ℕ)
  rw [← CFC.rpow_natCast A 2 hA.nonneg]
  norm_num

lemma matRpow_half_eq_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    matRpow A (1 / 2) = CFC.sqrt A :=
  (CFC.sqrt_eq_rpow (a := A)).symm

lemma matRpow_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p q : ℝ) :
    matRpow A (p + q) = matRpow A p * matRpow A q := by
  simp only [matRpow_eq_hermitian_cfc hA.posSemidef, hermitian_cfc_mul]
  refine hermitian_cfc_congr hA.isHermitian fun i => ?_
  exact Real.rpow_add (hA.eigenvalues_pos i) p q

lemma matRpow_mul_neg_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p : ℝ) :
    matRpow A p * matRpow A (-p) = 1 := by
  rw [← matRpow_add hA, add_neg_cancel, matRpow_zero hA.posSemidef]

lemma matRpow_neg_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p : ℝ) :
    matRpow A (-p) * matRpow A p = 1 := by
  rw [← matRpow_add hA, neg_add_cancel, matRpow_zero hA.posSemidef]

lemma matRpow_neg_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    matRpow A (-1) = A⁻¹ := by
  have hmul : A * matRpow A (-1) = 1 := by
    have h1 := matRpow_mul_neg_self hA 1
    rwa [matRpow_one hA.posSemidef] at h1
  exact (Matrix.inv_eq_right_inv hmul).symm

lemma matRpow_rpow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p q : ℝ) :
    matRpow (matRpow A p) q = matRpow A (p * q) := by
  have hp : (matRpow A p).PosDef := matRpow_posDef hA p
  calc
    matRpow (matRpow A p) q
        = cfc (fun x => x ^ q) (cfc (fun x => x ^ p) A) := by
            rw [matRpow_eq_hermitian_cfc hp.posSemidef, ← hp.isHermitian.cfc_eq,
              matRpow_eq_hermitian_cfc hA.posSemidef, ← hA.isHermitian.cfc_eq]
    _ = hA.isHermitian.cfc ((fun x => x ^ q) ∘ (fun x => x ^ p)) := by
          rw [hermitian_cfc_comp hA.isHermitian, hA.isHermitian.cfc_eq]
    _ = matRpow A (p * q) := by
          rw [matRpow_eq_hermitian_cfc hA.posSemidef]
          refine hermitian_cfc_congr hA.isHermitian fun i => ?_
          exact (Real.rpow_mul (hA.eigenvalues_pos i).le p q).symm

lemma matRpow_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p : ℝ) :
    matRpow A⁻¹ p = matRpow A (-p) := by
  rw [← matRpow_neg_one hA, matRpow_rpow hA (-1) p]
  ring_nf

lemma matRpow_neg_eq_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p : ℝ) :
    matRpow A (-p) = (matRpow A p)⁻¹ := by
  have hp : (matRpow A p).PosDef := matRpow_posDef hA p
  rw [← matRpow_neg_one hp, matRpow_rpow hA p (-1)]
  ring_nf

lemma matLog_matExp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    matLog (matExp H) = H := by
  have hE : (matExp H).PosDef := matExp_posDef hH
  calc
    matLog (matExp H) = cfc Real.log (cfc Real.exp H) := by
      rw [matLog_eq_hermitian_cfc hE.isHermitian, ← hE.isHermitian.cfc_eq,
        matExp_eq_hermitian_cfc hH, ← hH.cfc_eq]
    _ = hH.cfc (Real.log ∘ Real.exp) := by
      rw [hermitian_cfc_comp hH, hH.cfc_eq]
    _ = hH.cfc (fun x => x) := hermitian_cfc_congr hH fun i => Real.log_exp _
    _ = H := hermitian_cfc_id hH

lemma matExp_matLog {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    matExp (matLog A) = A := by
  have hL : (matLog A).IsHermitian := matLog_isHermitian hA.isHermitian
  calc
    matExp (matLog A) = cfc Real.exp (cfc Real.log A) := by
      rw [matExp_eq_hermitian_cfc hL, ← hL.cfc_eq,
        matLog_eq_hermitian_cfc hA.isHermitian, ← hA.isHermitian.cfc_eq]
    _ = hA.isHermitian.cfc (Real.exp ∘ Real.log) := by
      rw [hermitian_cfc_comp hA.isHermitian, hA.isHermitian.cfc_eq]
    _ = hA.isHermitian.cfc (fun x => x) :=
      hermitian_cfc_congr hA.isHermitian fun i => Real.exp_log (hA.eigenvalues_pos i)
    _ = A := hermitian_cfc_id hA.isHermitian

lemma matRpow_eq_matExp_smul_matLog {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    (p : ℝ) : matRpow A p = matExp ((p : ℂ) • matLog A) := by
  have hpL_eq : (p : ℂ) • matLog A = cfc (fun x => p * Real.log x) A := by
    rw [matLog_eq_hermitian_cfc hA.isHermitian, hermitian_cfc_smul, ← hA.isHermitian.cfc_eq]
  have hpL : ((p : ℂ) • matLog A).IsHermitian := by
    rw [hpL_eq, hA.isHermitian.cfc_eq]
    exact hermitian_cfc_isHermitian hA.isHermitian _
  calc
    matRpow A p = hA.isHermitian.cfc (fun x => x ^ p) :=
      matRpow_eq_hermitian_cfc hA.posSemidef p
    _ = hA.isHermitian.cfc (Real.exp ∘ (fun x => p * Real.log x)) := by
      refine hermitian_cfc_congr hA.isHermitian fun i => ?_
      simp only [Function.comp_apply, Real.rpow_def_of_pos (hA.eigenvalues_pos i), mul_comm]
    _ = cfc Real.exp (cfc (fun x => p * Real.log x) A) := by
      rw [← hA.isHermitian.cfc_eq, ← hermitian_cfc_comp hA.isHermitian]
    _ = matExp ((p : ℂ) • matLog A) := by
      rw [← hpL_eq, matExp_eq_hermitian_cfc hpL, ← hpL.cfc_eq]

lemma matRpow_matExp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (p : ℝ) :
    matRpow (matExp H) p = matExp ((p : ℂ) • H) := by
  rw [matRpow_eq_matExp_smul_matLog (matExp_posDef hH), matLog_matExp hH]

lemma matLog_matRpow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (p : ℝ) :
    matLog (matRpow A p) = (p : ℂ) • matLog A := by
  have hpL : ((p : ℂ) • matLog A).IsHermitian := by
    rw [matLog_eq_hermitian_cfc hA.isHermitian, hermitian_cfc_smul]
    exact hermitian_cfc_isHermitian hA.isHermitian _
  rw [matRpow_eq_matExp_smul_matLog hA p, matLog_matExp hpL]

lemma matRpow_nnrpow_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {p : ℝ} (hp : 0 < p) :
    matRpow A p = CFC.nnrpow A ⟨p, hp.le⟩ := by
  let q : ℝ≥0 := ⟨p, hp.le⟩
  have hq : 0 < q := hp
  exact (CFC.nnrpow_eq_rpow (a := A) (x := q) hq).symm

lemma continuousOn_matRpow_of_pos {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun X : Matrix (Fin d) (Fin d) ℂ => matRpow X p)
      {X : Matrix (Fin d) (Fin d) ℂ | 0 ≤ X} := by
  have h := CFC.continuousOn_nnrpow (A := Matrix (Fin d) (Fin d) ℂ) ⟨p, hp.le⟩
  refine h.congr fun X _ => ?_
  exact matRpow_nnrpow_eq X hp

lemma matRpow_smul_pureProj {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v) {c : ℝ} (hc : 0 ≤ c)
    {p : ℝ} (hp : 0 < p) :
    matRpow ((c : ℂ) • pureProj v) p = ((c ^ p : ℝ) : ℂ) • pureProj v := by
  let P := pureProj v
  have hP_herm : P.IsHermitian := pureProj_isHermitian v
  have hP_idem : P * P = P := pureProj_mul_self hv
  have h_eigs : ∀ i : Fin d, hP_herm.eigenvalues i = 0 ∨ hP_herm.eigenvalues i = 1 := by
    intro i
    have hmul : (hP_herm.cfc (fun x => x * x - x)) = 0 := by
      have hsub : hP_herm.cfc (fun x => x * x - x) =
          hP_herm.cfc (fun x => x) * hP_herm.cfc (fun x => x) +
            ((-1 : ℝ) : ℂ) • hP_herm.cfc (fun x => x) := by
        rw [hermitian_cfc_mul, hermitian_cfc_smul, hermitian_cfc_add]
        refine hermitian_cfc_congr hP_herm fun j => by ring
      rw [hsub, hermitian_cfc_id, hP_idem]
      simp
    let U : Matrix (Fin d) (Fin d) ℂ := hP_herm.eigenvectorUnitary
    let D := diagonal (RCLike.ofReal (K := ℂ) ∘ (fun x => x * x - x) ∘ hP_herm.eigenvalues)
    have hUDU : U * D * star U = 0 := by
      simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U, D] using hmul
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
    have hD : D = 0 := by
      calc
        D = (star U * U) * D * (star U * U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUDU, Matrix.mul_zero, Matrix.zero_mul]
    have hi := congrFun (congrFun hD i) i
    simp only [D, Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.zero_apply,
      RCLike.ofReal_eq_zero, sub_eq_zero] at hi
    have hfac : hP_herm.eigenvalues i * (hP_herm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcP_eq : (c : ℂ) • P = cfc (fun x => c * x) P := by
    rw [hP_herm.cfc_eq, ← hermitian_cfc_smul, hermitian_cfc_id]
  have hcP_psd : ((c : ℂ) • P).PosSemidef := by
    have h2 : (c : ℂ) • P = hP_herm.cfc (fun x => c * x) := by
      rw [hcP_eq, hP_herm.cfc_eq]
    rw [h2]
    exact hermitian_cfc_posSemidef hP_herm fun i =>
      mul_nonneg hc ((pureProj_posSemidef v).eigenvalues_nonneg i)
  have h1 : matRpow ((c : ℂ) • P) p = hP_herm.cfc (fun x => (c * x) ^ p) := by
    calc
      matRpow ((c : ℂ) • P) p
          = cfc (fun x => x ^ p) ((c : ℂ) • P) := by
              rw [matRpow_eq_hermitian_cfc hcP_psd, ← hcP_psd.isHermitian.cfc_eq]
      _ = cfc (fun x => x ^ p) (cfc (fun x => c * x) P) := by rw [hcP_eq]
      _ = hP_herm.cfc ((fun x => x ^ p) ∘ (fun x => c * x)) := by
            rw [hermitian_cfc_comp hP_herm, hP_herm.cfc_eq]
      _ = hP_herm.cfc (fun x => (c * x) ^ p) := rfl
  have h2 : ((c ^ p : ℝ) : ℂ) • P = hP_herm.cfc (fun x => c ^ p * x) := by
    rw [← hermitian_cfc_smul, hermitian_cfc_id]
  change matRpow ((c : ℂ) • P) p = ((c ^ p : ℝ) : ℂ) • P
  rw [h1, h2]
  refine hermitian_cfc_congr hP_herm fun i => ?_
  rcases h_eigs i with h0 | h1'
  · simp [h0, Real.zero_rpow hp.ne']
  · simp [h1']

/-! ### Unitary conjugation, polar unitary similarity, and Kubo-Ando geometric mean -/

lemma cfc_unitary_conj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) =
      (U : Matrix (Fin d) (Fin d) ℂ) * cfc f A * star (U : Matrix (Fin d) (Fin d) ℂ) := by
  let Φ : Matrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin d) (Fin d) ℂ) U).restrictScalars ℝ
  let φ : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ := Φ.toStarAlgHom
  have hφ_cont : Continuous φ :=
    Continuous.mul (Continuous.mul continuous_const continuous_id) continuous_const
  have hf_cont : ContinuousOn f (spectrum ℝ A) :=
    Set.Finite.continuousOn A.finite_real_spectrum _
  have hφa : IsSelfAdjoint (φ A) := by
    rw [isSelfAdjoint_iff]
    simp [φ, Φ, Unitary.conjStarAlgAut_apply, star_mul, hA.isSelfAdjoint.star_eq, Matrix.mul_assoc]
  simpa [φ, Φ, Unitary.conjStarAlgAut_apply] using
    (StarAlgHom.map_cfc φ f A hf_cont hφ_cont hA.isSelfAdjoint hφa).symm

lemma matRpow_unitary_conj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (p : ℝ) :
    matRpow ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) p =
      (U : Matrix (Fin d) (Fin d) ℂ) * matRpow A p * star (U : Matrix (Fin d) (Fin d) ℂ) := by
  have hU : IsUnit (U : Matrix (Fin d) (Fin d) ℂ) := Unitary.isUnit_coe
  have hUA : ((U : Matrix (Fin d) (Fin d) ℂ) * A *
      star (U : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
    hU.posSemidef_star_right_conjugate_iff.mpr hA
  rw [matRpow_eq_hermitian_cfc hUA, ← hUA.isHermitian.cfc_eq,
    matRpow_eq_hermitian_cfc hA, ← hA.isHermitian.cfc_eq]
  exact cfc_unitary_conj U hA.isHermitian (fun x => x ^ p)

lemma posDef_conjTranspose_mul_self_of_isUnit {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : IsUnit X) : (Xᴴ * X).PosDef := by
  have hdet : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  refine (Matrix.posSemidef_conjTranspose_mul_self X).posDef_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  exact mul_ne_zero (star_ne_zero.mpr hdet) hdet

lemma polar_unitary_conj {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : IsUnit X) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      X = (U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (1 / 2) ∧
      X * Xᴴ = (U : Matrix (Fin d) (Fin d) ℂ) * (Xᴴ * X) *
        star (U : Matrix (Fin d) (Fin d) ℂ) := by
  have hA : (Xᴴ * X).PosDef := posDef_conjTranspose_mul_self_of_isUnit hX
  let Umat : Matrix (Fin d) (Fin d) ℂ := X * matRpow (Xᴴ * X) (-(1 / 2))
  have hU_unit : IsUnit Umat := hX.mul (matRpow_posDef hA (-(1 / 2))).isUnit
  have h_star_mul : star Umat * Umat = 1 := by
    have h_herm : (matRpow (Xᴴ * X) (-(1 / 2))).IsHermitian :=
      matRpow_isHermitian hA.posSemidef _
    calc
      star Umat * Umat
          = matRpow (Xᴴ * X) (-(1 / 2)) * (Xᴴ * X) * matRpow (Xᴴ * X) (-(1 / 2)) := by
              simp only [Umat, star_eq_conjTranspose, conjTranspose_mul, h_herm.eq,
                Matrix.mul_assoc]
      _ = matRpow (Xᴴ * X) (-(1 / 2)) * matRpow (Xᴴ * X) 1 *
            matRpow (Xᴴ * X) (-(1 / 2)) := by
            rw [matRpow_one hA.posSemidef]
      _ = 1 := by
            rw [← matRpow_add hA, ← matRpow_add hA]
            have hexp : -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0 := by ring
            rw [hexp, matRpow_zero hA.posSemidef]
  have h_mul_star : Umat * star Umat = 1 := by
    obtain ⟨u, hu⟩ := hU_unit
    have h1 : star (u : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      simpa [hu] using h_star_mul
    have h2 : (u : Matrix (Fin d) (Fin d) ℂ) * star (u : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      calc
        (u : Matrix (Fin d) (Fin d) ℂ) * star (u : Matrix (Fin d) (Fin d) ℂ)
            = (u : Matrix (Fin d) (Fin d) ℂ) *
                (star (u : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ)) *
                (↑u⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
              simp [Matrix.mul_assoc]
        _ = 1 := by
              rw [h1, Matrix.mul_one, Units.mul_inv]
    simpa [hu] using h2
  let U : Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨Umat, Unitary.mem_iff.mpr ⟨h_star_mul, h_mul_star⟩⟩
  refine ⟨U, ?_, ?_⟩
  · calc
      X = X * (matRpow (Xᴴ * X) (-(1 / 2)) * matRpow (Xᴴ * X) (1 / 2)) := by
            rw [matRpow_neg_mul_self hA (1 / 2), Matrix.mul_one]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (1 / 2) := by
            simp [U, Umat, Matrix.mul_assoc]
  · have hX_eq : X = Umat * matRpow (Xᴴ * X) (1 / 2) := by
      calc
        X = X * (matRpow (Xᴴ * X) (-(1 / 2)) * matRpow (Xᴴ * X) (1 / 2)) := by
              rw [matRpow_neg_mul_self hA (1 / 2), Matrix.mul_one]
        _ = Umat * matRpow (Xᴴ * X) (1 / 2) := by simp [Umat, Matrix.mul_assoc]
    have h_herm : (matRpow (Xᴴ * X) (1 / 2)).IsHermitian :=
      matRpow_isHermitian hA.posSemidef _
    calc
      X * Xᴴ = Umat * (matRpow (Xᴴ * X) (1 / 2) * matRpow (Xᴴ * X) (1 / 2)) * Umatᴴ := by
            conv_lhs => rw [hX_eq]
            simp only [conjTranspose_mul, h_herm.eq, Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * (Xᴴ * X) *
            star (U : Matrix (Fin d) (Fin d) ℂ) := by
            rw [← matRpow_add hA]
            have hexp : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
            rw [hexp, matRpow_one hA.posSemidef]
            rfl

lemma realTrace_sandwiched_rpow_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (z : ℝ) :
    realTrace (matRpow (matRpow A (1 / 2) * B * matRpow A (1 / 2)) z) =
      realTrace (matRpow (matRpow B (1 / 2) * A * matRpow B (1 / 2)) z) := by
  let X : Matrix (Fin d) (Fin d) ℂ := matRpow B (1 / 2) * matRpow A (1 / 2)
  have hX_unit : IsUnit X :=
    (matRpow_posDef hB (1 / 2)).isUnit.mul (matRpow_posDef hA (1 / 2)).isUnit
  have hA_herm : (matRpow A (1 / 2)).IsHermitian := matRpow_isHermitian hA.posSemidef _
  have hB_herm : (matRpow B (1 / 2)).IsHermitian := matRpow_isHermitian hB.posSemidef _
  have h1 : Xᴴ * X = matRpow A (1 / 2) * B * matRpow A (1 / 2) := by
    calc
      Xᴴ * X = matRpow A (1 / 2) * (matRpow B (1 / 2) * matRpow B (1 / 2)) *
            matRpow A (1 / 2) := by
          simp only [X, conjTranspose_mul, hA_herm.eq, hB_herm.eq, Matrix.mul_assoc]
      _ = matRpow A (1 / 2) * B * matRpow A (1 / 2) := by
          rw [← matRpow_add hB, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1), matRpow_one hB.posSemidef]
  have h2 : X * Xᴴ = matRpow B (1 / 2) * A * matRpow B (1 / 2) := by
    calc
      X * Xᴴ = matRpow B (1 / 2) * (matRpow A (1 / 2) * matRpow A (1 / 2)) *
            matRpow B (1 / 2) := by
          simp only [X, conjTranspose_mul, hA_herm.eq, hB_herm.eq, Matrix.mul_assoc]
      _ = matRpow B (1 / 2) * A * matRpow B (1 / 2) := by
          rw [← matRpow_add hA, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1), matRpow_one hA.posSemidef]
  obtain ⟨U, -, hUconj⟩ := polar_unitary_conj hX_unit
  rw [← h1, ← h2, hUconj]
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  rw [matRpow_unitary_conj U hXX z]
  unfold realTrace
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self U, Matrix.one_mul]

lemma posDef_sandwich {d : ℕ} {M T : Matrix (Fin d) (Fin d) ℂ}
    (hM_herm : M.IsHermitian) (hM_unit : IsUnit M) (hT : T.PosDef) :
    (M * T * M).PosDef := by
  have h1 : (M * T * star M).PosDef := hM_unit.posDef_star_right_conjugate_iff.mpr hT
  simpa [star_eq_conjTranspose, hM_herm.eq] using h1

lemma opGeomMean_posDef {d : ℕ} {P T : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hT : T.PosDef) (θ : ℝ) :
    (opGeomMean P T θ).PosDef := by
  unfold opGeomMean
  have hPh : (matRpow P (1 / 2)).PosDef := matRpow_posDef hP (1 / 2)
  have hPnh : (matRpow P (-(1 / 2))).PosDef := matRpow_posDef hP (-(1 / 2))
  have h_inner : (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))).PosDef :=
    posDef_sandwich hPnh.isHermitian hPnh.isUnit hT
  exact posDef_sandwich hPh.isHermitian hPh.isUnit (matRpow_posDef h_inner θ)

lemma opGeomMean_isHermitian {d : ℕ} {P T : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hT : T.PosDef) (θ : ℝ) :
    (opGeomMean P T θ).IsHermitian :=
  (opGeomMean_posDef hP hT θ).isHermitian

lemma opGeomMean_zero {d : ℕ} {P T : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hT : T.PosDef) :
    opGeomMean P T 0 = P := by
  unfold opGeomMean
  have hPnh : (matRpow P (-(1 / 2))).PosDef := matRpow_posDef hP (-(1 / 2))
  have h_inner : (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))).PosDef :=
    posDef_sandwich hPnh.isHermitian hPnh.isUnit hT
  rw [matRpow_zero h_inner.posSemidef, Matrix.mul_one, ← matRpow_add hP,
    (by ring : (1 / 2 : ℝ) + 1 / 2 = 1), matRpow_one hP.posSemidef]

lemma opGeomMean_one {d : ℕ} {P T : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hT : T.PosDef) :
    opGeomMean P T 1 = T := by
  unfold opGeomMean
  have hPnh : (matRpow P (-(1 / 2))).PosDef := matRpow_posDef hP (-(1 / 2))
  have h_inner : (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))).PosDef :=
    posDef_sandwich hPnh.isHermitian hPnh.isUnit hT
  rw [matRpow_one h_inner.posSemidef]
  calc
    matRpow P (1 / 2) * (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) *
        matRpow P (1 / 2)
        = (matRpow P (1 / 2) * matRpow P (-(1 / 2))) * T *
            (matRpow P (-(1 / 2)) * matRpow P (1 / 2)) := by
          simp only [Matrix.mul_assoc]
    _ = T := by
          rw [matRpow_mul_neg_self hP (1 / 2), matRpow_neg_mul_self hP (1 / 2),
            Matrix.one_mul, Matrix.mul_one]

private lemma ring_sandwich_unitary_cancel {R : Type*} [Ring R] (a b c u v : R) (hvu : v * u = 1) :
    (a * b * v) * (u * c * v) * (u * b * a) = a * (b * c * b) * a := by
  calc
    (a * b * v) * (u * c * v) * (u * b * a)
        = a * (b * (v * u) * c * (v * u) * b) * a := by simp only [mul_assoc]
    _ = a * (b * c * b) * a := by rw [hvu, mul_one, mul_one]

private lemma ring_sandwich_cancel_middle {R : Type*} [Ring R] (a b c d e : R)
    (had : a * d = 1) (hbe : b * e = 1) :
    (a * b * a) * (d * e * d) = 1 ∧ (a * c * d) * (a * c * d) = a * (c * (d * a) * c) * d := by
  refine ⟨?_, by simp only [mul_assoc]⟩
  calc
    (a * b * a) * (d * e * d)
        = a * (b * (a * d) * e) * d := by simp only [mul_assoc]
    _ = 1 := by rw [had, mul_one, hbe, mul_one, had]

/-- Kubo-Ando symmetry of the weighted operator geometric mean:
`P #_θ T = T #_(1 - θ) P` for all `P, T ≻ 0` and `θ ∈ ℝ`. -/
theorem opGeomMean_symm {d : ℕ} {P T : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hT : T.PosDef) (θ : ℝ) :
    opGeomMean P T θ = opGeomMean T P (1 - θ) := by
  have hPh : (matRpow P (1 / 2)).PosDef := matRpow_posDef hP (1 / 2)
  have hPnh : (matRpow P (-(1 / 2))).PosDef := matRpow_posDef hP (-(1 / 2))
  have hTh : (matRpow T (1 / 2)).PosDef := matRpow_posDef hT (1 / 2)
  have hTnh : (matRpow T (-(1 / 2))).PosDef := matRpow_posDef hT (-(1 / 2))
  let X : Matrix (Fin d) (Fin d) ℂ := matRpow T (1 / 2) * matRpow P (-(1 / 2))
  have hX_unit : IsUnit X := hTh.isUnit.mul hPnh.isUnit
  have hA_eq : Xᴴ * X = matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2)) := by
    calc
      Xᴴ * X = matRpow P (-(1 / 2)) * (matRpow T (1 / 2) * matRpow T (1 / 2)) *
            matRpow P (-(1 / 2)) := by
          simp only [X, conjTranspose_mul, hPnh.isHermitian.eq, hTh.isHermitian.eq,
            Matrix.mul_assoc]
      _ = matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2)) := by
          rw [← matRpow_add hT, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1), matRpow_one hT.posSemidef]
  have hA_pos : (Xᴴ * X).PosDef := hA_eq.symm ▸ posDef_sandwich hPnh.isHermitian hPnh.isUnit hT
  obtain ⟨U, hX_polar, hXX_conj⟩ := polar_unitary_conj hX_unit
  have hB_pos : (matRpow T (-(1 / 2)) * P * matRpow T (-(1 / 2))).PosDef :=
    posDef_sandwich hTnh.isHermitian hTnh.isUnit hP
  have hB_inv : (matRpow T (-(1 / 2)) * P * matRpow T (-(1 / 2)))⁻¹ = X * Xᴴ := by
    have hXX : X * Xᴴ = matRpow T (1 / 2) * P⁻¹ * matRpow T (1 / 2) := by
      calc
        X * Xᴴ = matRpow T (1 / 2) * (matRpow P (-(1 / 2)) * matRpow P (-(1 / 2))) *
              matRpow T (1 / 2) := by
            simp only [X, conjTranspose_mul, hPnh.isHermitian.eq, hTh.isHermitian.eq,
              Matrix.mul_assoc]
        _ = matRpow T (1 / 2) * P⁻¹ * matRpow T (1 / 2) := by
            rw [← matRpow_add hP, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1), matRpow_neg_one hP]
    have hmul : (matRpow T (-(1 / 2)) * P * matRpow T (-(1 / 2))) * (X * Xᴴ) = 1 := by
      rw [hXX]
      exact (ring_sandwich_cancel_middle (matRpow T (-(1 / 2))) P 0 (matRpow T (1 / 2)) P⁻¹
        (matRpow_neg_mul_self hT (1 / 2))
        (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit))).1
    exact Matrix.inv_eq_right_inv hmul
  have hB_rpow : matRpow (matRpow T (-(1 / 2)) * P * matRpow T (-(1 / 2))) (1 - θ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (θ - 1) *
        star (U : Matrix (Fin d) (Fin d) ℂ) := by
    have h1 : matRpow (matRpow T (-(1 / 2)) * P * matRpow T (-(1 / 2))) (1 - θ) =
        matRpow (matRpow T (-(1 / 2)) * P * matRpow T (-(1 / 2)))⁻¹ (θ - 1) := by
      rw [matRpow_inv hB_pos (θ - 1)]
      congr 1
      ring
    rw [h1, hB_inv, hXX_conj]
    exact matRpow_unitary_conj U hA_pos.posSemidef (θ - 1)
  have hTh_right : matRpow T (1 / 2) =
      (U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (1 / 2) * matRpow P (1 / 2) := by
    calc
      matRpow T (1 / 2) = X * matRpow P (1 / 2) := by
        simp only [X, Matrix.mul_assoc, matRpow_neg_mul_self hP (1 / 2), Matrix.mul_one]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (1 / 2) * matRpow P (1 / 2) :=
        congrArg (· * matRpow P (1 / 2)) hX_polar
  have hTh_left : matRpow T (1 / 2) =
      matRpow P (1 / 2) * matRpow (Xᴴ * X) (1 / 2) * star (U : Matrix (Fin d) (Fin d) ℂ) := by
    have h := congrArg conjTranspose hTh_right
    have hAh : (matRpow (Xᴴ * X) (1 / 2)).IsHermitian := matRpow_isHermitian hA_pos.posSemidef _
    simpa only [conjTranspose_mul, hTh.isHermitian.eq, hPh.isHermitian.eq, hAh.eq,
      star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hUU : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have h_split : matRpow (Xᴴ * X) θ =
      matRpow (Xᴴ * X) (1 / 2) * matRpow (Xᴴ * X) (θ - 1) * matRpow (Xᴴ * X) (1 / 2) := by
    rw [← matRpow_add hA_pos, ← matRpow_add hA_pos]
    exact congrArg (matRpow (Xᴴ * X)) (by ring)
  unfold opGeomMean
  rw [← hA_eq, hB_rpow]
  calc
    matRpow P (1 / 2) * matRpow (Xᴴ * X) θ * matRpow P (1 / 2)
        = matRpow P (1 / 2) *
            (matRpow (Xᴴ * X) (1 / 2) * matRpow (Xᴴ * X) (θ - 1) * matRpow (Xᴴ * X) (1 / 2)) *
            matRpow P (1 / 2) := by
            rw [h_split]
    _ = (matRpow P (1 / 2) * matRpow (Xᴴ * X) (1 / 2) * star (U : Matrix (Fin d) (Fin d) ℂ)) *
          ((U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (θ - 1) *
            star (U : Matrix (Fin d) (Fin d) ℂ)) *
          ((U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (1 / 2) * matRpow P (1 / 2)) := by
            exact (ring_sandwich_unitary_cancel (matRpow P (1 / 2)) (matRpow (Xᴴ * X) (1 / 2))
              (matRpow (Xᴴ * X) (θ - 1)) (U : Matrix (Fin d) (Fin d) ℂ)
              (star (U : Matrix (Fin d) (Fin d) ℂ)) hUU).symm
    _ = matRpow T (1 / 2) *
          ((U : Matrix (Fin d) (Fin d) ℂ) * matRpow (Xᴴ * X) (θ - 1) *
            star (U : Matrix (Fin d) (Fin d) ℂ)) *
          matRpow T (1 / 2) := by
            rw [← hTh_left, ← hTh_right]

lemma opGeomMean_inv {d : ℕ} {P T : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hT : T.PosDef) (θ : ℝ) :
    (opGeomMean P T θ)⁻¹ = opGeomMean P⁻¹ T⁻¹ θ := by
  unfold opGeomMean
  have hPnh : (matRpow P (-(1 / 2))).PosDef := matRpow_posDef hP (-(1 / 2))
  have hA : (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))).PosDef :=
    posDef_sandwich hPnh.isHermitian hPnh.isUnit hT
  have h_inner_inv :
      matRpow P⁻¹ (-(1 / 2)) * T⁻¹ * matRpow P⁻¹ (-(1 / 2)) =
        (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2)))⁻¹ := by
    rw [matRpow_inv hP (-(1 / 2)), neg_neg]
    have hmul : (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) *
        (matRpow P (1 / 2) * T⁻¹ * matRpow P (1 / 2)) = 1 :=
      (ring_sandwich_cancel_middle (matRpow P (-(1 / 2))) T 0 (matRpow P (1 / 2)) T⁻¹
        (matRpow_neg_mul_self hP (1 / 2))
        (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit))).1
    exact (Matrix.inv_eq_right_inv hmul).symm
  rw [h_inner_inv, matRpow_inv hA θ, matRpow_inv hP (1 / 2)]
  have hmul : (matRpow P (1 / 2) * matRpow (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) θ *
      matRpow P (1 / 2)) *
      (matRpow P (-(1 / 2)) * matRpow (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) (-θ) *
      matRpow P (-(1 / 2))) = 1 :=
    (ring_sandwich_cancel_middle (matRpow P (1 / 2))
      (matRpow (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) θ) 0
      (matRpow P (-(1 / 2)))
      (matRpow (matRpow P (-(1 / 2)) * T * matRpow P (-(1 / 2))) (-θ))
      (matRpow_mul_neg_self hP (1 / 2))
      (matRpow_mul_neg_self hA θ)).1
  exact Matrix.inv_eq_right_inv hmul

/-! ### Weyl eigenvalue monotonicity and trace monotonicity -/

/-- **Weyl Eigenvalue Monotonicity**: if `A ≤ B` are Hermitian matrices in `Matrix (Fin d) (Fin d) ℂ`,
then their decreasingly sorted eigenvalues satisfy `λ_k(A) ≤ λ_k(B)` for every `k`. -/
theorem eigenvalues₀_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (k : Fin (Fintype.card (Fin d))) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  let E := EuclideanSpace ℂ (Fin d)
  let N := Fintype.card (Fin d)
  have hn : Module.finrank ℂ E = N := finrank_euclideanSpace
  let hTA : (Matrix.toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  let hTB : (Matrix.toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  let bA : OrthonormalBasis (Fin N) ℂ E := hTA.eigenvectorBasis hn
  let bB : OrthonormalBasis (Fin N) ℂ E := hTB.eigenvectorBasis hn
  let LA : E →ₗ[ℂ] ({i : Fin N // k < i} → ℂ) :=
    { toFun := fun x j => bA.repr x j.1
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  let LB : E →ₗ[ℂ] ({i : Fin N // i < k} → ℂ) :=
    { toFun := fun x j => bB.repr x j.1
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  let L := LA.prod LB
  have hcard_lt : Fintype.card {i : Fin N // i < k} = k.1 := by
    have e1 : {i : Fin N // i < k} ≃ Fin k.1 :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.1, hi⟩
        invFun := fun j => ⟨⟨j.1, Nat.lt_trans j.isLt k.isLt⟩, j.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e1, Fintype.card_fin]
  have hcard_gt : Fintype.card {i : Fin N // k < i} = N - (k.1 + 1) := by
    have h_compl := Fintype.card_subtype_compl (p := fun i : Fin N => i ≤ k)
    have h_le : Fintype.card {i : Fin N // i ≤ k} = k.1 + 1 := by
      have e2 : {i : Fin N // i ≤ k} ≃ Fin (k.1 + 1) :=
        { toFun := fun ⟨i, hi⟩ => ⟨i.1, Nat.lt_succ_of_le hi⟩
          invFun := fun j => ⟨⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩, Nat.le_of_lt_succ j.isLt⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e2, Fintype.card_fin]
    have heq : Fintype.card {i : Fin N // k < i} = Fintype.card {i : Fin N // ¬ i ≤ k} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_le.symm)
    rw [heq, h_compl, Fintype.card_fin, h_le]
  have hfin_cod : Module.finrank ℂ (({i : Fin N // k < i} → ℂ) × ({i : Fin N // i < k} → ℂ)) <
      Module.finrank ℂ E := by
    rw [hn, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, hcard_gt, hcard_lt]
    have hk := k.isLt
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    exact (not_le_of_gt hfin_cod) hle
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hxA : ∀ i : Fin N, k < i → bA.repr x i = 0 := by
    intro i hi
    have h0 := (Prod.ext_iff.mp (LinearMap.mem_ker.mp hx_mem)).1
    exact congrFun h0 ⟨i, hi⟩
  have hxB : ∀ i : Fin N, i < k → bB.repr x i = 0 := by
    intro i hi
    have h0 := (Prod.ext_iff.mp (LinearMap.mem_ker.mp hx_mem)).2
    exact congrFun h0 ⟨i, hi⟩
  have h_rayleigh : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian),
      let hTM : (Matrix.toEuclideanLin M).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
      let bM : OrthonormalBasis (Fin N) ℂ E := hTM.eigenvectorBasis hn
      quadForm (WithLp.ofLp x) M = ∑ i : Fin N, hM.eigenvalues₀ i * ‖bM.repr x i‖ ^ 2 := by
    intro M hM hTM bM
    have h_inner : @inner ℂ E _ x (Matrix.toEuclideanLin M x) =
        @inner ℂ (EuclideanSpace ℂ (Fin N)) _ (bM.repr x) (bM.repr (Matrix.toEuclideanLin M x)) :=
      (bM.repr.inner_map_map x (Matrix.toEuclideanLin M x)).symm
    have h_lhs : (@inner ℂ E _ x (Matrix.toEuclideanLin M x)).re =
        quadForm (WithLp.ofLp x) M := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, quadForm, dotProduct_comm]
    have h_rhs : (@inner ℂ (EuclideanSpace ℂ (Fin N)) _ (bM.repr x)
        (bM.repr (Matrix.toEuclideanLin M x))).re =
        ∑ i : Fin N, hM.eigenvalues₀ i * ‖bM.repr x i‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hsum : (bM.repr (Matrix.toEuclideanLin M x)).ofLp ⬝ᵥ star (bM.repr x).ofLp =
          ((∑ i : Fin N, hM.eigenvalues₀ i * ‖bM.repr x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        have happ := hTM.eigenvectorBasis_apply_self_apply hn x i
        change (bM.repr (Matrix.toEuclideanLin M x)).ofLp i =
          (hM.eigenvalues₀ i : ℂ) * (bM.repr x).ofLp i at happ
        rw [happ]
        calc
          (hM.eigenvalues₀ i : ℂ) * (bM.repr x).ofLp i * (starRingEnd ℂ) ((bM.repr x).ofLp i)
              = (hM.eigenvalues₀ i : ℂ) *
                  ((bM.repr x).ofLp i * (starRingEnd ℂ) ((bM.repr x).ofLp i)) := by ring
          _ = ((hM.eigenvalues₀ i * ‖bM.repr x i‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj']
                push_cast
                rfl
      rw [hsum, Complex.ofReal_re]
    rw [← h_lhs, h_inner, h_rhs]
  have h_norm_A : ∑ i : Fin N, ‖bA.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq (bA.repr x), bA.repr.norm_map]
  have h_norm_B : ∑ i : Fin N, ‖bB.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq (bB.repr x), bB.repr.norm_map]
  have h_low : hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ quadForm (WithLp.ofLp x) A := by
    rw [h_rayleigh A hA, ← h_norm_A, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hik : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
    · rw [hxA i (lt_of_not_ge hik)]
      simp
  have h_high : quadForm (WithLp.ofLp x) B ≤ hB.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [h_rayleigh B hB, ← h_norm_B, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hki : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hki) (sq_nonneg _)
    · rw [hxB i (lt_of_not_ge hki)]
      simp
  have h_mid : quadForm (WithLp.ofLp x) A ≤ quadForm (WithLp.ofLp x) B :=
    quadForm_mono (WithLp.ofLp x) hAB
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  exact le_of_mul_le_mul_right (le_trans h_low (le_trans h_mid h_high)) hx_pos

lemma realTrace_hermitian_cfc_eq_sum_eigenvalues₀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    realTrace (hA.cfc f) = ∑ k : Fin (Fintype.card (Fin d)), f (hA.eigenvalues₀ k) := by
  rw [realTrace_hermitian_cfc hA f]
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  exact Equiv.sum_comp e (fun k => f (hA.eigenvalues₀ k))

lemma eigenvalues₀_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (k : Fin (Fintype.card (Fin d))) :
    0 < hA.isHermitian.eigenvalues₀ k := by
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have h : hA.isHermitian.eigenvalues (e.symm k) = hA.isHermitian.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← h]
  exact hA.eigenvalues_pos (e.symm k)

lemma realTrace_matRpow_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) {z : ℝ} (hz : 0 ≤ z) :
    realTrace (matRpow A z) ≤ realTrace (matRpow B z) := by
  rw [matRpow_eq_hermitian_cfc hA.posSemidef, matRpow_eq_hermitian_cfc hB.posSemidef,
    realTrace_hermitian_cfc_eq_sum_eigenvalues₀, realTrace_hermitian_cfc_eq_sum_eigenvalues₀]
  refine Finset.sum_le_sum fun k _ => ?_
  exact Real.rpow_le_rpow (eigenvalues₀_pos_of_posDef hA k).le
    (eigenvalues₀_mono hA.isHermitian hB.isHermitian hAB k) hz

lemma realTrace_matExp_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    realTrace (matExp A) ≤ realTrace (matExp B) := by
  rw [matExp_eq_hermitian_cfc hA, matExp_eq_hermitian_cfc hB,
    realTrace_hermitian_cfc_eq_sum_eigenvalues₀, realTrace_hermitian_cfc_eq_sum_eigenvalues₀]
  refine Finset.sum_le_sum fun k _ => ?_
  exact Real.exp_le_exp.mpr (eigenvalues₀_mono hA hB hAB k)

end PureBoundaryPower
