import BlockDiagMemory.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Hadamard

/-!
# Joint-Exponent Quantum Spectral Envelope and Four-Corner Hadamard Interpolation

This module develops the exact spectral theory of joint-exponent subnormalized root fidelity
for finite-dimensional binary quantum experiments:
* Basis-independent Hermitian functional calculus via Lagrange interpolation on finite spectra,
  establishing unitary-diagonalization formulas and tensor-power multiplicativity for arbitrary
  functions `f : ℝ → ℝ` (including discontinuous support projections and real powers on positive
  spectra);
* Singular values, Schatten sums `schattenSum`, operator-norm squared `opNormSq`, minimum
  positive-eigenvalue negative logarithm `minPosNegLog` (`H_ρ`), and the exact joint-exponent
  quantum spectral function `experimentSpectralFn` (`g_X(u, v)`);
* Four-corner complex interpolation via `Complex.HadamardThreeLines`, proving the finite-`m`
  joint-exponent spectral lower bound `experimentEnvelope Y x y ≤ finiteJointExponent Y m x y`
  (`U_Y(x, y) ≤ U_{Y, m}(x, y)`) unconditionally for all `m ≥ 1` and `x, y ≥ 0`;
* Coordinate upper Lipschitz bounds `g_X(u, v) - g_X(0, v) ≤ u H_{X_0}` and
  `g_X(u, v) - g_X(u, 0) ≤ v H_{X_1}` on `[0, 1]^2`, yielding bounded-box truncation
  invariance of `experimentEnvelope`.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate Polynomial
open scoped MatrixOrder ComplexOrder

/-! ## 1. Basis-Independent Spectral Calculus and Eigenvalue Multisets -/

/-- Polynomial evaluation commutes with unitary diagonalization. -/
lemma aeval_unitary_conj_diagonal {idx : Type*} [Fintype idx] [DecidableEq idx]
    {W : Matrix idx idx ℂ} (hWW' : W * Wᴴ = 1) (hWW : Wᴴ * W = 1)
    (δ : idx → ℂ) (Q : Polynomial ℂ) :
    Polynomial.aeval (W * diagonal δ * Wᴴ) Q =
      W * diagonal (fun i => Polynomial.aeval (δ i) Q) * Wᴴ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, hp, hq]
      simp only [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : ∀ k : ℕ, (W * diagonal δ * Wᴴ) ^ k =
          W * diagonal (fun i => δ i ^ k) * Wᴴ := by
        intro k
        induction k with
        | zero =>
            simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
            exact hWW'.symm
        | succ k ih =>
            rw [pow_succ, ih]
            have hassoc : (W * diagonal (fun i => δ i ^ k) * Wᴴ) * (W * diagonal δ * Wᴴ) =
                W * (diagonal (fun i => δ i ^ k) * diagonal δ) * Wᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Wᴴ W, hWW, Matrix.one_mul]
            rw [hassoc, Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
      rw [hpow n, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.aeval_monomial]

/-- For any Hermitian matrix `H = W * diagonal d * Wᴴ` with unitary `W` and real `d : idx → ℝ`,
`hH.cfc f` equals `W * diagonal (f ∘ d) * Wᴴ` for **every** function `f : ℝ → ℝ`
(even discontinuous ones), via Lagrange interpolation on the finite spectrum. -/
theorem hermitian_cfc_eq_of_unitary_diag {idx : Type*} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} (hH : H.IsHermitian)
    {W : Matrix idx idx ℂ} (hW : W ∈ Matrix.unitaryGroup idx ℂ)
    (d : idx → ℝ)
    (hH_eq : H = W * diagonal (fun i => ((d i : ℝ) : ℂ)) * Wᴴ)
    (f : ℝ → ℝ) :
    hH.cfc f = W * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * Wᴴ := by
  classical
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues ∪ Finset.univ.image d
  let P : Polynomial ℝ := Lagrange.interpolate S id f
  have hP_eval : ∀ x ∈ S, Polynomial.eval x P = f x := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  let P_C : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hP_C_aeval : ∀ x : ℝ, Polynomial.aeval (x : ℂ) P_C = ((Polynomial.eval x P : ℝ) : ℂ) := by
    have hgen : ∀ (Q : Polynomial ℝ) (x : ℝ),
        Polynomial.aeval (x : ℂ) (Q.map (algebraMap ℝ ℂ)) = ((Polynomial.eval x Q : ℝ) : ℂ) := by
      intro Q x
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
          rw [Polynomial.map_add, map_add, hp, hq, Polynomial.eval_add, Complex.ofReal_add]
      | monomial n a =>
          simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    exact hgen P
  have hU_mem : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
    hH.eigenvectorUnitary.2
  have hUU' : (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUU : (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hH_spec : H = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have h1 : Polynomial.aeval H P_C = hH.cfc f := by
    conv_lhs => rw [hH_spec]
    rw [aeval_unitary_conj_diagonal hUU' hUU]
    dsimp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hstar : star (hH.eigenvectorUnitary : Matrix idx idx ℂ) =
        (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
    rw [hstar]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    rw [hP_C_aeval (hH.eigenvalues i), hP_eval (hH.eigenvalues i)]
    · rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hWW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have h2 : Polynomial.aeval H P_C = W * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [hH_eq]
    rw [aeval_unitary_conj_diagonal hWW' hWW]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    rw [hP_C_aeval (d i), hP_eval (d i)]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact h1.symm.trans h2

/-- Any unitary diagonalization `H = W * diagonal d * Wᴴ` of a Hermitian matrix has the exact
same eigenvalue multiset as `hH.eigenvalues`. -/
theorem hermitian_eigenvalues_multiset_eq {idx : Type*} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} (hH : H.IsHermitian)
    {W : Matrix idx idx ℂ} (hW : W ∈ Matrix.unitaryGroup idx ℂ)
    (d : idx → ℝ)
    (hH_eq : H = W * diagonal (fun i => ((d i : ℝ) : ℂ)) * Wᴴ) :
    Multiset.map hH.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hchar : H.charpoly = ∏ i : idx, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hH_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc Wᴴ W, hWW, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots1 := hH.roots_charpoly_eq_eigenvalues
  have hroots2 : H.charpoly.roots =
      Multiset.map (fun i : idx => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hEqC : Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val =
      Multiset.map (fun i : idx => ((d i : ℝ) : ℂ)) Finset.univ.val :=
    hroots1.symm.trans hroots2
  have hRe := congr_arg (Multiset.map Complex.re) hEqC
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, Complex.ofReal_re] at hRe
  exact hRe

lemma hermitian_sum_eigenvalues_eq {idx : Type*} [Fintype idx] [DecidableEq idx]
    {H : Matrix idx idx ℂ} (hH : H.IsHermitian)
    {W : Matrix idx idx ℂ} (hW : W ∈ Matrix.unitaryGroup idx ℂ)
    (d : idx → ℝ)
    (hH_eq : H = W * diagonal (fun i => ((d i : ℝ) : ℂ)) * Wᴴ)
    (f : ℝ → ℝ) :
    ∑ i : idx, f (hH.eigenvalues i) = ∑ i : idx, f (d i) := by
  have hm := congr_arg (fun m => (Multiset.map f m).sum)
    (hermitian_eigenvalues_multiset_eq hH hW d hH_eq)
  simpa only [Finset.sum, Multiset.map_map, Function.comp_def] using hm

lemma hermitian_sup_eigenvalues_eq {idx : Type*} [Fintype idx] [DecidableEq idx] [Nonempty idx]
    {H : Matrix idx idx ℂ} (hH : H.IsHermitian)
    {W : Matrix idx idx ℂ} (hW : W ∈ Matrix.unitaryGroup idx ℂ)
    (d : idx → ℝ)
    (hH_eq : H = W * diagonal (fun i => ((d i : ℝ) : ℂ)) * Wᴴ)
    (f : ℝ → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => f (hH.eigenvalues i)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => f (d i)) := by
  have hm := hermitian_eigenvalues_multiset_eq hH hW d hH_eq
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have hmem : hH.eigenvalues i ∈ Multiset.map d Finset.univ.val := by
      rw [← hm]
      exact Multiset.mem_map_of_mem hH.eigenvalues (Finset.mem_univ i)
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hdj⟩
    rw [← hdj]
    exact Finset.le_sup' (fun k => f (d k)) (Finset.mem_univ j)
  · rw [Finset.sup'_le_iff]
    intro j _
    have hmem : d j ∈ Multiset.map hH.eigenvalues Finset.univ.val := by
      rw [hm]
      exact Multiset.mem_map_of_mem d (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hmem with ⟨i, _, hij⟩
    rw [← hij]
    exact Finset.le_sup' (fun k => f (hH.eigenvalues k)) (Finset.mem_univ i)

/-! ## 2. Support Projection, Positive-Spectrum Real Powers, and Singular Values -/

/-- Orthogonal projection onto the support (positive eigenspace) of a PSD matrix `M`. -/
def supportProj {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) : Matrix idx idx ℂ :=
  hM.isHermitian.cfc (fun x => if 0 < x then 1 else 0)

/-- Real power `M^p` restricted to the positive spectrum of a PSD matrix `M` (`0` on `ker M`). -/
def psdRpow {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (p : ℝ) : Matrix idx idx ℂ :=
  hM.isHermitian.cfc (fun x => if 0 < x then x ^ p else 0)

/-- Strictly positive definite regularization `M + (1 - supportProj M)` agreeing with `M` on
`range(M)` and equal to `1` on `ker(M)`. -/
def regularizedPosDef {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) : Matrix idx idx ℂ :=
  hM.isHermitian.cfc (fun x => if 0 < x then x else 1)

lemma psdRpow_zero_eq_supportProj {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) :
    psdRpow M hM 0 = supportProj M hM := by
  unfold psdRpow supportProj
  congr 1
  funext x
  by_cases hx : 0 < x <;> simp [hx]

lemma psdRpow_posSemidef {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (p : ℝ) :
    (psdRpow M hM p).PosSemidef := by
  unfold psdRpow Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hstar : star (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
      (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
  rw [hstar]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  simp only [Function.comp_apply]
  have hnn : (0 : ℝ) ≤ if 0 < hM.isHermitian.eigenvalues i then
      (hM.isHermitian.eigenvalues i) ^ p else 0 := by
    split_ifs with h
    · exact Real.rpow_nonneg (le_of_lt h) p
    · exact le_refl 0
  change (0 : ℂ) ≤ (((if 0 < hM.isHermitian.eigenvalues i then
      (hM.isHermitian.eigenvalues i) ^ p else 0 : ℝ) : ℂ))
  exact_mod_cast hnn

lemma supportProj_posSemidef {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) :
    (supportProj M hM).PosSemidef := by
  rw [← psdRpow_zero_eq_supportProj]
  exact psdRpow_posSemidef M hM 0

lemma psdRpow_isHermitian {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (p : ℝ) :
    (psdRpow M hM p).IsHermitian :=
  (psdRpow_posSemidef M hM p).isHermitian

lemma supportProj_isHermitian {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) :
    (supportProj M hM).IsHermitian :=
  (supportProj_posSemidef M hM).isHermitian

lemma psdRpow_half_eq_sqrt {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) :
    psdRpow M hM (1 / 2) = CFC.sqrt M := by
  rw [cfc_sqrt_eq_spectral hM]
  unfold psdRpow Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hstar : star (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
      (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
  rw [hstar]
  congr 2
  refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
  simp only [Function.comp_apply]
  by_cases hpos : 0 < hM.isHermitian.eigenvalues i
  · simp only [hpos, ↓reduceIte]; rw [← Real.sqrt_eq_rpow]; rfl
  · have h0 : hM.isHermitian.eigenvalues i = 0 :=
      le_antisymm (not_lt.mp hpos) (hM.eigenvalues_nonneg i)
    simp [hpos, h0]

lemma psdRpow_mul_psdRpow {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (p q : ℝ) :
    psdRpow M hM p * psdRpow M hM q = psdRpow M hM (p + q) := by
  have hUU' : (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
      (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  unfold psdRpow Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply]
  have hstar : star (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
      (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
  rw [hstar]
  generalize (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = U at hUU' ⊢
  have hassoc : (U * diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ p else 0) ∘
        hM.isHermitian.eigenvalues) * Uᴴ) *
      (U * diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ q else 0) ∘
        hM.isHermitian.eigenvalues) * Uᴴ) =
      U * (diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ p else 0) ∘
        hM.isHermitian.eigenvalues) *
      diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ q else 0) ∘
        hM.isHermitian.eigenvalues)) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
  rw [hassoc, Matrix.diagonal_mul_diagonal]
  congr 2
  refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
  simp only [Function.comp_apply]
  by_cases hpos : 0 < hM.isHermitian.eigenvalues i
  · simp only [hpos, ↓reduceIte]
    exact_mod_cast (Real.rpow_add hpos p q).symm
  · simp [hpos]

lemma supportProj_mul_self {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) :
    supportProj M hM * M = M := by
  have hM1 : psdRpow M hM 1 = M := by
    unfold psdRpow Matrix.IsHermitian.cfc
    have hspec := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec ⊢
    conv_rhs => rw [hspec]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    simp only [Function.comp_apply]
    by_cases hpos : 0 < hM.isHermitian.eigenvalues i
    · simp [hpos]
    · have h0 : hM.isHermitian.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp hpos) (hM.eigenvalues_nonneg i)
      simp [h0]
  calc supportProj M hM * M
      = psdRpow M hM 0 * psdRpow M hM 1 := by rw [← psdRpow_zero_eq_supportProj, hM1]
    _ = psdRpow M hM (0 + 1) := psdRpow_mul_psdRpow M hM 0 1
    _ = M := by rw [zero_add, hM1]

/-- If `0 ≤ P ≤ α • C`, then `supportProj C * CFC.sqrt P = CFC.sqrt P` and
`CFC.sqrt P * supportProj C = CFC.sqrt P`. -/
lemma sqrt_mul_supportProj_of_loewnerLE {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P C : Matrix idx idx ℂ} (hP : P.PosSemidef) (hC : C.PosSemidef)
    {α : ℝ} (_hα : 0 ≤ α) (hle : LoewnerLE P ((α : ℂ) • C)) :
    CFC.sqrt P * supportProj C hC = CFC.sqrt P ∧
      supportProj C hC * CFC.sqrt P = CFC.sqrt P := by
  obtain ⟨projC, hprojC_eq⟩ : ∃ projC : Matrix idx idx ℂ, projC = supportProj C hC := ⟨_, rfl⟩
  rw [← hprojC_eq]
  have hproj_herm : projC.IsHermitian := by
    rw [hprojC_eq]; exact supportProj_isHermitian C hC
  have hproj_idem : projC * projC = projC := by
    rw [hprojC_eq, ← psdRpow_zero_eq_supportProj, psdRpow_mul_psdRpow, add_zero]
  have h1proj_C : (1 - projC) * C = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hprojC_eq, supportProj_mul_self C hC, sub_self]
  have h1proj_herm : (1 - projC)ᴴ = 1 - projC := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hproj_herm.eq]
  have h_zero_P : (1 - projC) * P * (1 - projC) = 0 := by
    have hle1 := loewnerLE_conjTranspose_mul_mul hle (1 - projC)
    rw [h1proj_herm, Matrix.mul_smul, Matrix.smul_mul, h1proj_C, Matrix.zero_mul, smul_zero] at hle1
    have hle2 : LoewnerLE 0 ((1 - projC) * P * (1 - projC)) := by
      have hEq : (1 - projC) * P * (1 - projC) = (1 - projC) * P * (1 - projC)ᴴ := by
        rw [h1proj_herm]
      rw [LoewnerLE, sub_zero, hEq]
      exact hP.mul_mul_conjTranspose_same (1 - projC)
    exact loewnerLE_antisymm hle1 hle2
  obtain ⟨SP, hSP_eq⟩ : ∃ SP : Matrix idx idx ℂ, SP = CFC.sqrt P := ⟨_, rfl⟩
  rw [← hSP_eq]
  have hSP_herm : SP.IsHermitian := by
    rw [hSP_eq]; exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).1
  have hSPP : SP * SP = P := by
    rw [hSP_eq]; exact CFC.sqrt_mul_sqrt_self P hP.nonneg
  have h_prod0 : ((1 - projC) * SP) * ((1 - projC) * SP)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, hSP_herm.eq, h1proj_herm]
    calc ((1 - projC) * SP) * (SP * (1 - projC))
        = (1 - projC) * (SP * SP) * (1 - projC) := by simp only [Matrix.mul_assoc]
      _ = (1 - projC) * P * (1 - projC) := by rw [hSPP]
      _ = 0 := h_zero_P
  have h1 : (1 - projC) * SP = 0 :=
    Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [h_prod0, Matrix.trace_zero])
  have hleft : projC * SP = SP := by
    have : SP - projC * SP = 0 := by simpa only [Matrix.sub_mul, Matrix.one_mul] using h1
    exact (sub_eq_zero.mp this).symm
  have hright : SP * projC = SP := by
    have := congr_arg Matrix.conjTranspose hleft
    rwa [Matrix.conjTranspose_mul, hSP_herm.eq, hproj_herm.eq] at this
  exact ⟨hright, hleft⟩

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Tensor-power multiplicativity of `psdRpow` for every exponent `p : ℝ`. -/
theorem psdRpow_tensorPowerMat {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (m : ℕ) (p : ℝ) :
    psdRpow (tensorPowerMat M m) (tensorPowerMat_posSemidef hM m) p =
      tensorPowerMat (psdRpow M hM p) m := by
  let U : Matrix idx idx ℂ := hM.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hM.isHermitian.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let Um : Matrix (Fin m → idx) (Fin m → idx) ℂ := tensorPowerMat U m
  have hUm_mem : Um ∈ Matrix.unitaryGroup (Fin m → idx) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Umᴴ * Um = 1
    dsimp only [Um]
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hUU, tensorPowerMat_one]
  let ev := hM.isHermitian.eigenvalues
  let dm : (Fin m → idx) → ℝ := fun x => ∏ t : Fin m, ev (x t)
  have hM_spec : M = U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ := by
    have h := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hDiag_pow : tensorPowerMat (diagonal (fun i => ((ev i : ℝ) : ℂ))) m =
      diagonal (fun x => ((dm x : ℝ) : ℂ)) := by
    ext x y
    simp only [tensorPowerMat_apply, Matrix.diagonal_apply, dm]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.ofReal_prod]
    · simp only [hxy, ↓reduceIte]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  have hMm_eq : tensorPowerMat M m = Um * diagonal (fun x => ((dm x : ℝ) : ℂ)) * Umᴴ := by
    conv_lhs => rw [hM_spec]
    rw [← tensorPowerMat_mul, ← tensorPowerMat_mul, ← tensorPowerMat_conjTranspose, hDiag_pow]
  let f : ℝ → ℝ := fun x => if 0 < x then x ^ p else 0
  have hcfc := hermitian_cfc_eq_of_unitary_diag
    (tensorPowerMat_posSemidef hM m).isHermitian hUm_mem dm hMm_eq f
  change psdRpow (tensorPowerMat M m) (tensorPowerMat_posSemidef hM m) p = _ at hcfc
  rw [hcfc]
  have hRHS_spec : psdRpow M hM p = U * diagonal (fun i => ((f (ev i) : ℝ) : ℂ)) * Uᴴ := by
    rfl
  rw [hRHS_spec, ← tensorPowerMat_mul, ← tensorPowerMat_mul, ← tensorPowerMat_conjTranspose]
  congr 2
  ext x y
  simp only [Matrix.diagonal_apply, tensorPowerMat_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, f, dm]
    by_cases hall : ∀ t : Fin m, 0 < ev (x t)
    · have hprod_pos : 0 < ∏ t : Fin m, ev (x t) :=
        Finset.prod_pos fun t _ => hall t
      simp only [hprod_pos, ↓reduceIte]
      have h_each : ∀ t : Fin m,
          (((if 0 < ev (x t) then (ev (x t)) ^ p else 0 : ℝ) : ℂ)) =
          (((ev (x t)) ^ p : ℝ) : ℂ) := fun t => by simp [hall t]
      simp_rw [h_each, ← Complex.ofReal_prod]
      congr 1
      exact finset_prod_rpow_of_nonneg Finset.univ (fun t => ev (x t))
        (fun t _ => le_of_lt (hall t)) p
    · push_neg at hall
      rcases hall with ⟨t₀, ht₀⟩
      have h0 : ev (x t₀) = 0 := le_antisymm ht₀ (hM.eigenvalues_nonneg (x t₀))
      have hprod0 : (∏ t : Fin m, ev (x t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t₀) h0
      simp only [hprod0, lt_irrefl, ↓reduceIte, Complex.ofReal_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      simp [h0]
  · simp only [hxy, ↓reduceIte]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm

lemma supportProj_tensorPowerMat {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (m : ℕ) :
    supportProj (tensorPowerMat M m) (tensorPowerMat_posSemidef hM m) =
      tensorPowerMat (supportProj M hM) m := by
  simp only [← psdRpow_zero_eq_supportProj]
  exact psdRpow_tensorPowerMat M hM m 0

/-- Singular values of a square complex matrix `M`, defined as the square roots of the
eigenvalues of `Mᴴ * M`. -/
def singularValues {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) : idx → ℝ :=
  fun i => Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

lemma singularValues_nonneg {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (i : idx) : 0 ≤ singularValues M i :=
  Real.sqrt_nonneg _

/-- Singular value decomposition `M = U_M * diagonal (singularValues M) * V_Mᴴ` with
unitary `U_M, V_M ∈ Matrix.unitaryGroup idx ℂ`. -/
theorem exists_svd {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) :
    ∃ U_M ∈ Matrix.unitaryGroup idx ℂ, ∃ V_M ∈ Matrix.unitaryGroup idx ℂ,
      M = U_M * diagonal (fun i => ((singularValues M i : ℝ) : ℂ)) * V_Mᴴ := by
  obtain ⟨U, hU_mem, hpolar⟩ := exists_unitary_polar_decomp M
  obtain ⟨V_M, hV_mem, hsqrt⟩ : ∃ V_M ∈ Matrix.unitaryGroup idx ℂ,
      CFC.sqrt (Mᴴ * M) = V_M * diagonal (fun i => ((singularValues M i : ℝ) : ℂ)) * V_Mᴴ :=
    ⟨_, (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary.2,
      cfc_sqrt_eq_spectral (Matrix.posSemidef_conjTranspose_mul_self M)⟩
  refine ⟨U * V_M, Submonoid.mul_mem (Matrix.unitaryGroup idx ℂ) hU_mem hV_mem,
    V_M, hV_mem, ?_⟩
  conv_lhs => rw [hpolar, hsqrt]
  simp only [Matrix.mul_assoc]

/-- Schatten `r`-th power singular-value sum `∑_i σ_i(M)^r`. -/
def schattenSum {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (r : ℝ) : ℝ :=
  ∑ i : idx, (singularValues M i) ^ r

/-- Squared operator norm `max_i σ_i(M)^2 = max_i λ_i(Mᴴ * M)` (or `0` on empty index type). -/
def opNormSq {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) : ℝ :=
  if h : (Finset.univ : Finset idx).Nonempty then
    Finset.univ.sup' h (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues
  else 0

lemma opNormSq_nonneg {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) : 0 ≤ opNormSq M := by
  unfold opNormSq
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    exact le_trans ((Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i₀)
      (Finset.le_sup' _ hi₀)
  · exact le_refl 0

lemma opNormSq_bound_loewner {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) :
    LoewnerLE (Mᴴ * M) ((opNormSq M : ℂ) • (1 : Matrix idx idx ℂ)) := by
  let hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  let U : Matrix idx idx ℂ := hPSD.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hPSD.isHermitian.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hspec : Mᴴ * M = U * diagonal (Complex.ofReal ∘ hPSD.isHermitian.eigenvalues) * Uᴴ := by
    have h := hPSD.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hone : ((opNormSq M : ℂ) • (1 : Matrix idx idx ℂ)) =
      U * diagonal (fun _ => (opNormSq M : ℂ)) * Uᴴ := by
    have h1 : (opNormSq M : ℂ) • (1 : Matrix idx idx ℂ) =
        diagonal (fun _ => (opNormSq M : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc ((opNormSq M : ℂ) • (1 : Matrix idx idx ℂ))
        = (opNormSq M : ℂ) • (U * Uᴴ) := by rw [hUU']
      _ = U * ((opNormSq M : ℂ) • (1 : Matrix idx idx ℂ)) * Uᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = U * diagonal (fun _ => (opNormSq M : ℂ)) * Uᴴ := by rw [h1]
  rw [LoewnerLE, hone, hspec]
  have hsub : U * diagonal (fun _ => (opNormSq M : ℂ)) * Uᴴ -
      U * diagonal (Complex.ofReal ∘ hPSD.isHermitian.eigenvalues) * Uᴴ =
      U * diagonal (fun i => ((opNormSq M - hPSD.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hle : hPSD.isHermitian.eigenvalues i ≤ opNormSq M := by
    unfold opNormSq
    rw [dif_pos ⟨i, Finset.mem_univ i⟩]
    exact Finset.le_sup' _ (Finset.mem_univ i)
  have h0 : (0 : ℝ) ≤ opNormSq M - hPSD.isHermitian.eigenvalues i := sub_nonneg.mpr hle
  exact_mod_cast h0

/-- Multiplicativity of `schattenSum` under `m`-fold tensor power `tensorPowerMat`. -/
theorem schattenSum_tensorPowerMat {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    schattenSum (tensorPowerMat M m) r = (schattenSum M r) ^ m := by
  let hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  let U : Matrix idx idx ℂ := hPSD.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hPSD.isHermitian.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let Um : Matrix (Fin m → idx) (Fin m → idx) ℂ := tensorPowerMat U m
  have hUm_mem : Um ∈ Matrix.unitaryGroup (Fin m → idx) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Umᴴ * Um = 1
    dsimp only [Um]
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hUU, tensorPowerMat_one]
  let ev := hPSD.isHermitian.eigenvalues
  let dm : (Fin m → idx) → ℝ := fun x => ∏ t : Fin m, ev (x t)
  have hMM_spec : Mᴴ * M = U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ := by
    have h := hPSD.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hDiag_pow : tensorPowerMat (diagonal (fun i => ((ev i : ℝ) : ℂ))) m =
      diagonal (fun x => ((dm x : ℝ) : ℂ)) := by
    ext x y
    simp only [tensorPowerMat_apply, Matrix.diagonal_apply, dm]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.ofReal_prod]
    · simp only [hxy, ↓reduceIte]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  have hMm_eq : (tensorPowerMat M m)ᴴ * tensorPowerMat M m =
      Um * diagonal (fun x => ((dm x : ℝ) : ℂ)) * Umᴴ := by
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hMM_spec,
      ← tensorPowerMat_mul, ← tensorPowerMat_mul, ← tensorPowerMat_conjTranspose, hDiag_pow]
  have hsum := hermitian_sum_eigenvalues_eq
    (Matrix.posSemidef_conjTranspose_mul_self (tensorPowerMat M m)).isHermitian
    hUm_mem dm hMm_eq (fun t => (Real.sqrt t) ^ r)
  unfold schattenSum singularValues
  rw [hsum]
  have h_prod : ∀ x : Fin m → idx,
      (Real.sqrt (dm x)) ^ r = ∏ t : Fin m, (Real.sqrt (ev (x t))) ^ r := by
    intro x
    dsimp only [dm]
    have hsqrt_prod : Real.sqrt (∏ t : Fin m, ev (x t)) = ∏ t : Fin m, Real.sqrt (ev (x t)) := by
      rw [Real.sqrt_eq_rpow]
      simp_rw [Real.sqrt_eq_rpow]
      exact finset_prod_rpow_of_nonneg Finset.univ (fun t => ev (x t))
        (fun t _ => hPSD.eigenvalues_nonneg (x t)) (1 / 2)
    rw [hsqrt_prod]
    exact finset_prod_rpow_of_nonneg Finset.univ (fun t => Real.sqrt (ev (x t)))
      (fun t _ => Real.sqrt_nonneg _) r
  simp_rw [h_prod]
  have _ := hr
  have hpow_prod : (∑ i : idx, (Real.sqrt (ev i)) ^ r) ^ m =
      ∏ _t : Fin m, ∑ i : idx, (Real.sqrt (ev i)) ^ r := by
    simp [Finset.prod_const]
  rw [hpow_prod, Fintype.prod_sum]

/-- Multiplicativity of `opNormSq` under `m`-fold tensor power `tensorPowerMat`. -/
theorem opNormSq_tensorPowerMat {idx : Type*} [Fintype idx] [DecidableEq idx] [Nonempty idx]
    (M : Matrix idx idx ℂ) (m : ℕ) :
    opNormSq (tensorPowerMat M m) = (opNormSq M) ^ m := by
  let hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  let U : Matrix idx idx ℂ := hPSD.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hPSD.isHermitian.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let Um : Matrix (Fin m → idx) (Fin m → idx) ℂ := tensorPowerMat U m
  have hUm_mem : Um ∈ Matrix.unitaryGroup (Fin m → idx) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Umᴴ * Um = 1
    dsimp only [Um]
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hUU, tensorPowerMat_one]
  let ev := hPSD.isHermitian.eigenvalues
  let dm : (Fin m → idx) → ℝ := fun x => ∏ t : Fin m, ev (x t)
  have hMM_spec : Mᴴ * M = U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ := by
    have h := hPSD.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hDiag_pow : tensorPowerMat (diagonal (fun i => ((ev i : ℝ) : ℂ))) m =
      diagonal (fun x => ((dm x : ℝ) : ℂ)) := by
    ext x y
    simp only [tensorPowerMat_apply, Matrix.diagonal_apply, dm]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.ofReal_prod]
    · simp only [hxy, ↓reduceIte]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  have hMm_eq : (tensorPowerMat M m)ᴴ * tensorPowerMat M m =
      Um * diagonal (fun x => ((dm x : ℝ) : ℂ)) * Umᴴ := by
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul, hMM_spec,
      ← tensorPowerMat_mul, ← tensorPowerMat_mul, ← tensorPowerMat_conjTranspose, hDiag_pow]
  have hsup := hermitian_sup_eigenvalues_eq
    (Matrix.posSemidef_conjTranspose_mul_self (tensorPowerMat M m)).isHermitian
    hUm_mem dm hMm_eq id
  unfold opNormSq
  rw [dif_pos Finset.univ_nonempty, dif_pos Finset.univ_nonempty]
  simp only [id_eq] at hsup
  rw [hsup]
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ev
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    calc ∏ t : Fin m, ev (x t)
        ≤ ∏ _t : Fin m, Finset.univ.sup' Finset.univ_nonempty ev :=
          finset_prod_le_prod_of_nonneg Finset.univ (fun t => ev (x t))
            (fun _ => Finset.univ.sup' Finset.univ_nonempty ev)
            (fun t _ => hPSD.eigenvalues_nonneg (x t))
            (fun t _ => Finset.le_sup' ev (Finset.mem_univ (x t)))
      _ = (Finset.univ.sup' Finset.univ_nonempty ev) ^ m := by
          simp [Finset.prod_const]
  · let x_max : Fin m → idx := fun _ => i_max
    have hval : dm x_max = (Finset.univ.sup' Finset.univ_nonempty ev) ^ m := by
      simp [dm, x_max, hi_max, Finset.prod_const]
    rw [← hval]
    exact Finset.le_sup' dm (Finset.mem_univ x_max)

/-! ## 3. Quantum Spectral Function `g_X`, `H_ρ`, and Joint-Exponent Fidelity `U_{X, n}` -/

/-- Negative logarithm of the minimum positive eigenvalue of a PSD matrix `ρ`:
`H_ρ = max_{i : λ_i(ρ) > 0} (-log λ_i(ρ))` (or `0` if `ρ = 0`). -/
def minPosNegLog {idx : Type*} [Fintype idx] [DecidableEq idx]
    (ρ : Matrix idx idx ℂ) (hρ : ρ.PosSemidef) : ℝ :=
  let posSet := Finset.univ.filter (fun i : idx => 0 < hρ.isHermitian.eigenvalues i)
  if h : posSet.Nonempty then
    posSet.sup' h (fun i => -Real.log (hρ.isHermitian.eigenvalues i))
  else 0

lemma minPosNegLog_nonneg_of_state {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ρ : Matrix idx idx ℂ} (hρ : IsQuantumState ρ) :
    0 ≤ minPosNegLog ρ hρ.1 := by
  rcases hρ with ⟨hρ_psd, hρ_tr⟩
  unfold minPosNegLog
  dsimp only
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    have hpos : 0 < hρ_psd.isHermitian.eigenvalues i₀ := (Finset.mem_filter.mp hi₀).2
    have hle1 : hρ_psd.isHermitian.eigenvalues i₀ ≤ 1 := by
      have htr : ρ.trace.re = ∑ j : idx, hρ_psd.isHermitian.eigenvalues j := by
        rw [hρ_psd.isHermitian.trace_eq_sum_eigenvalues]; simp
      have htr1 : ρ.trace.re = 1 := by rw [hρ_tr]; simp
      rw [← htr1, htr]
      exact Finset.single_le_sum (fun j _ => hρ_psd.eigenvalues_nonneg j) (Finset.mem_univ i₀)
    have hlog : 0 ≤ -Real.log (hρ_psd.isHermitian.eigenvalues i₀) :=
      neg_nonneg.mpr (Real.log_nonpos (le_of_lt hpos) hle1)
    exact le_trans hlog (Finset.le_sup'
      (fun i => -Real.log (hρ_psd.isHermitian.eigenvalues i)) hi₀)
  · exact le_refl 0

/-- Exact quantum joint-exponent spectral function `g_X(u, v)` on `[0, 1]^2`:
* `g_X(0, 0) = -log ‖Π_A Π_B‖_op^2` when `u + v ≤ 0`;
* `g_X(u, v) = -(u + v) log Tr((B^{v/2} A^u B^{v/2})^{1/(u+v)}) = -2 log ‖A^{u/2} B^{v/2}‖_{2/(u+v)}`
  when `u + v > 0`. -/
def experimentSpectralFn {idx : Type*} [Fintype idx] [DecidableEq idx]
    (X : BinaryExperiment idx) (w : ℝ × ℝ) : ℝ :=
  if w.1 + w.2 ≤ 0 then
    -Real.log (opNormSq (supportProj X.state0 X.h0.1 * supportProj X.state1 X.h1.1))
  else
    -(w.1 + w.2) * Real.log (schattenSum
      (psdRpow X.state0 X.h0.1 (w.1 / 2) * psdRpow X.state1 X.h1.1 (w.2 / 2))
      (2 / (w.1 + w.2)))

/-- Asymptotic joint-exponent envelope `U_X(x, y) = sup_{w ∈ [0, 1]^2} (g_X(w) - w_1 x - w_2 y)`. -/
def experimentEnvelope {idx : Type*} [Fintype idx] [DecidableEq idx]
    (X : BinaryExperiment idx) (x y : ℝ) : ℝ :=
  jointExponentEnvelope (experimentSpectralFn X) x y

/-- Squared subnormalized joint-exponent fidelity `sup { F(P, Q)^2 : 0 ≤ P ≤ α A, Tr P ≤ 1, ... }`. -/
def jointExponentFidelitySq {idx : Type*} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) (α β : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ P Q : Matrix idx idx ℂ,
    P.PosSemidef ∧ LoewnerLE P ((α : ℂ) • A) ∧ P.trace.re ≤ 1 ∧
    Q.PosSemidef ∧ LoewnerLE Q ((β : ℂ) • B) ∧ Q.trace.re ≤ 1 ∧
    v = (rootFidelity P Q) ^ 2 }

/-- Finite-`n` joint-exponent fidelity exponent `U_{X, n}(x, y) = -n^{-1} log F_{A_n, B_n}(e^{nx}, e^{ny})^2`. -/
def finiteJointExponent {idx : Type*} [Fintype idx] [DecidableEq idx]
    (X : BinaryExperiment idx) (n : ℕ) (x y : ℝ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log
    (jointExponentFidelitySq (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n)
      (Real.exp (n * x)) (Real.exp (n * y)))

lemma rootFidelity_le_one_of_trace_le_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P Q : Matrix idx idx ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPtr : P.trace.re ≤ 1) (hQtr : Q.trace.re ≤ 1) :
    rootFidelity P Q ≤ 1 := by
  obtain ⟨ΨP, ΨQ, hΨP, hΨQ, htr⟩ := uhlmann_exists_optimal_purification hP hQ
  have h1 : (ΨPᴴ * ΨQ).trace = ∑ p : idx × idx, star (ΨP p.1 p.2) * ΨQ p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  have hP_sum : ∑ p : idx × idx, ‖ΨP p.1 p.2‖ ^ 2 = P.trace.re := by
    rw [← hΨP, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : ΨP i j * star (ΨP i j) = ((‖ΨP i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hQ_sum : ∑ p : idx × idx, ‖ΨQ p.1 p.2‖ ^ 2 = Q.trace.re := by
    rw [← hΨQ, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : ΨQ i j * star (ΨQ i j) = ((‖ΨQ i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hsq : (rootFidelity P Q) ^ 2 ≤ 1 := by
    have hnorm : ‖(ΨPᴴ * ΨQ).trace‖ = rootFidelity P Q := by
      rw [htr, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg P Q)]
    rw [← hnorm, h1]
    calc ‖∑ p : idx × idx, star (ΨP p.1 p.2) * ΨQ p.1 p.2‖ ^ 2
        ≤ (∑ p : idx × idx, ‖star (ΨP p.1 p.2) * ΨQ p.1 p.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ p : idx × idx, ‖ΨP p.1 p.2‖ * ‖ΨQ p.1 p.2‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ p : idx × idx, ‖ΨP p.1 p.2‖ ^ 2) * (∑ p : idx × idx, ‖ΨQ p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = P.trace.re * Q.trace.re := by rw [hP_sum, hQ_sum]
      _ ≤ 1 * 1 := mul_le_mul hPtr hQtr (posSemidef_trace_re_nonneg hQ) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [rootFidelity_nonneg P Q]

lemma jointExponentFidelitySq_bddAbove {idx : Type*} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) (α β : ℝ) :
    BddAbove { v : ℝ | ∃ P Q : Matrix idx idx ℂ,
      P.PosSemidef ∧ LoewnerLE P ((α : ℂ) • A) ∧ P.trace.re ≤ 1 ∧
      Q.PosSemidef ∧ LoewnerLE Q ((β : ℂ) • B) ∧ Q.trace.re ≤ 1 ∧
      v = (rootFidelity P Q) ^ 2 } := by
  refine ⟨1, ?_⟩
  rintro v ⟨P, Q, hP, _, hPtr, hQ, _, hQtr, rfl⟩
  have h1 := rootFidelity_le_one_of_trace_le_one hP hQ hPtr hQtr
  nlinarith [rootFidelity_nonneg P Q]

lemma nonOrthogonal_trace_re_pos {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal) :
    0 < (X.state0 * X.state1).trace.re ∧ (X.state0 * X.state1).trace.im = 0 := by
  let SA := CFC.sqrt X.state0
  have hSA_psd : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSA_herm : SA.IsHermitian := hSA_psd.isHermitian
  have hSAA : SA * SA = X.state0 := CFC.sqrt_mul_sqrt_self X.state0 X.h0.1.nonneg
  let M := SA * X.state1 * SA
  have hM_psd : M.PosSemidef := by
    have : M = SA * X.state1 * SAᴴ := by rw [hSA_herm.eq]
    rw [this]
    exact X.h1.1.mul_mul_conjTranspose_same SA
  have htr_eq : (X.state0 * X.state1).trace = M.trace := by
    dsimp only [M]
    rw [← hSAA, Matrix.mul_assoc SA SA X.state1, Matrix.trace_mul_comm SA (SA * X.state1),
      Matrix.mul_assoc]
  have him : (X.state0 * X.state1).trace.im = 0 := by
    rw [htr_eq]; exact posSemidef_trace_im_zero hM_psd
  have hre_nn : 0 ≤ (X.state0 * X.state1).trace.re := by
    rw [htr_eq]; exact posSemidef_trace_re_nonneg hM_psd
  refine ⟨lt_of_le_of_ne hre_nn fun h0 => hX ?_, him⟩
  apply Complex.ext <;> simp [← h0, him]

/-! ## 4. Four-Corner Hadamard Three-Lines Theorem and `U_Y ≤ U_{Y, m}` -/

/-- One-dimensional Hadamard Three-Lines Lemma for any finite exponential sum
`f(z) = ∑_k c_k exp(α_k z)` bounded by `1` on `Re z = 0` and `Re z = 1`. -/
lemma hadamard_exp_sum_le_one {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (α : ι → ℝ)
    (h0 : ∀ t : ℝ, ‖∑ k : ι, c k * Complex.exp ((α k : ℂ) * (Complex.I * (t : ℂ)))‖ ≤ 1)
    (h1 : ∀ t : ℝ, ‖∑ k : ι, c k * Complex.exp ((α k : ℂ) * (1 + Complex.I * (t : ℂ)))‖ ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑ k : ι, c k * Complex.exp ((α k : ℂ) * (s : ℂ))‖ ≤ 1 := by
  let f : ℂ → ℂ := fun z => ∑ k : ι, c k * Complex.exp ((α k : ℂ) * z)
  have hdiff : Differentiable ℂ f := by
    intro z
    refine DifferentiableAt.fun_sum fun k _ => ?_
    exact ((differentiableAt_id.const_mul (α k : ℂ)).cexp).const_mul (c k)
  have hbnd : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ k : ι, ‖c k‖ * Real.exp |α k|, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, f]
    have hz_re : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    calc ‖∑ k : ι, c k * Complex.exp ((α k : ℂ) * z)‖
        ≤ ∑ k : ι, ‖c k * Complex.exp ((α k : ℂ) * z)‖ := norm_sum_le _ _
      _ ≤ ∑ k : ι, ‖c k‖ * Real.exp |α k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_exp]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          calc α k * z.re ≤ |α k * z.re| := le_abs_self _
            _ = |α k| * |z.re| := abs_mul _ _
            _ = |α k| * z.re := by rw [abs_of_nonneg hz_re.1]
            _ ≤ |α k| * 1 := mul_le_mul_of_nonneg_left hz_re.2 (abs_nonneg _)
            _ = |α k| := mul_one _
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ 1 := by
    intro z hz
    have hre : z.re = 0 := hz
    have hz_eq : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    rw [hz_eq]
    exact h0 z.im
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖f z‖ ≤ 1 := by
    intro z hz
    have hre : z.re = 1 := hz
    have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    rw [hz_eq]
    exact h1 z.im
  have hs_mem : (s : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simpa [Complex.HadamardThreeLines.verticalClosedStrip] using hs
  have hmain := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    zero_lt_one hs_mem hdiff.diffContOnCl hbnd hleft hright
  simpa using hmain

/-- Frobenius / Hilbert-Schmidt Cauchy-Schwarz bound `‖Tr(A * B)‖^2 ≤ Tr(Aᴴ A) * Tr(Bᴴ B)`. -/
lemma norm_trace_mul_sq_le_hs {idx : Type*} [Fintype idx]
    (A B : Matrix idx idx ℂ) :
    ‖(A * B).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  have h1 : (A * B).trace = ∑ p : idx × idx, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hA : (Aᴴ * A).trace.re = ∑ p : idx × idx, ‖A p.1 p.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hB : (Bᴴ * B).trace.re = ∑ p : idx × idx, ‖B p.2 p.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : star (B j i) * B j i = ((‖B j i‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  rw [h1, hA, hB]
  calc ‖∑ p : idx × idx, A p.1 p.2 * B p.2 p.1‖ ^ 2
      ≤ (∑ p : idx × idx, ‖A p.1 p.2 * B p.2 p.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ p : idx × idx, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun p _ => norm_mul _ _
    _ ≤ (∑ p : idx × idx, ‖A p.1 p.2‖ ^ 2) * (∑ p : idx × idx, ‖B p.2 p.1‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

lemma hs_norm_mul_contraction_right_le {idx : Type*} [Fintype idx] [DecidableEq idx]
    (A K : Matrix idx idx ℂ) (hK : LoewnerLE (K * Kᴴ) 1) :
    ((A * K)ᴴ * (A * K)).trace.re ≤ (Aᴴ * A).trace.re := by
  have htr1 : ((A * K)ᴴ * (A * K)).trace = (A * (K * Kᴴ) * Aᴴ).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.trace_mul_comm (Kᴴ * Aᴴ) (A * K)]
    simp [Matrix.mul_assoc]
  have htr2 : (Aᴴ * A).trace = (A * 1 * Aᴴ).trace := by
    rw [Matrix.mul_one, Matrix.trace_mul_comm Aᴴ A]
  rw [htr1, htr2]
  exact loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hK A)

lemma hs_norm_mul_contraction_left_le {idx : Type*} [Fintype idx] [DecidableEq idx]
    (K B : Matrix idx idx ℂ) (hK : LoewnerLE (Kᴴ * K) 1) :
    ((K * B)ᴴ * (K * B)).trace.re ≤ (Bᴴ * B).trace.re := by
  have hEq : (K * B)ᴴ * (K * B) = Bᴴ * (Kᴴ * K) * B := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hEq]
  have hle := loewnerLE_conjTranspose_mul_mul hK Bᴴ
  simpa [Matrix.mul_one] using loewnerLE_trace_re hle

private lemma reg_inv_loewner_contraction {idx : Type*} [Fintype idx] [DecidableEq idx]
    {C P S U : Matrix idx idx ℂ}
    {d : idx → ℝ} (hd_nn : ∀ i, 0 ≤ d i)
    (hC_spec : C = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)
    {α : ℝ} (hα : 0 < α) (hPC : LoewnerLE P ((α : ℂ) • C))
    (hS_herm : S.IsHermitian) (hSS : S * S = P)
    (hU_U : U * Uᴴ = 1) (hU_U' : Uᴴ * U = 1)
    (ev : idx → ℝ)
    (hev_def : ∀ i, ev i = α * (if 0 < d i then d i else 1)) :
    LoewnerLE (S * (U * diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * Uᴴ) * S) 1 := by
  have hev_pos : ∀ i, 0 < ev i := by
    intro i; rw [hev_def i]; apply mul_pos hα; split_ifs with h <;> linarith
  let invC := U * diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * Uᴴ
  let C_reg := U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ
  have hC_le_reg : LoewnerLE ((α : ℂ) • C) C_reg := by
    have hαC : (α : ℂ) • C = U * diagonal (fun i => ((α * d i : ℝ) : ℂ)) * Uᴴ := by
      rw [hC_spec, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [LoewnerLE, hαC]
    dsimp only [C_reg]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsubD : diagonal (fun i => ((ev i : ℝ) : ℂ)) -
        diagonal (fun i => ((α * d i : ℝ) : ℂ)) =
        diagonal (fun i => ((ev i - α * d i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsubD]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [hev_def i]
    by_cases hpos : 0 < d i
    · simp [hpos]
    · have h0 : d i = 0 := le_antisymm (not_lt.mp hpos) (hd_nn i)
      simp only [h0, lt_irrefl, ↓reduceIte, mul_one, mul_zero, sub_zero]
      exact_mod_cast le_of_lt hα
  have hP_le_reg : LoewnerLE P C_reg := loewnerLE_trans hPC hC_le_reg
  let D_is := diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ))
  let invSqrtC := U * D_is * Uᴴ
  have hinvSqrt_herm : invSqrtCᴴ = invSqrtC := by
    dsimp only [invSqrtC, D_is]
    have hst : star (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) =
        fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) := by funext i; simp [RCLike.star_def]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hst, Matrix.mul_assoc]
  have hinvSqrt_sq : invSqrtC * invSqrtC = invC := by
    dsimp only [invSqrtC]
    calc (U * D_is * Uᴴ) * (U * D_is * Uᴴ)
        = U * D_is * (Uᴴ * U) * D_is * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D_is * D_is) * Uᴴ := by rw [hU_U', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = invC := by
          dsimp only [D_is, invC]
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
          norm_cast
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hev_pos i))]
  have hreg_cancel : invSqrtC * C_reg * invSqrtCᴴ = 1 := by
    rw [hinvSqrt_herm]
    let D_c := diagonal (fun i => ((ev i : ℝ) : ℂ))
    change (U * D_is * Uᴴ) * (U * D_c * Uᴴ) * (U * D_is * Uᴴ) = 1
    have h1 : D_is * D_c * D_is = 1 := by
      dsimp only [D_is, D_c]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
      have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
      have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i :=
        Real.mul_self_sqrt (le_of_lt (hev_pos i))
      have hcalc : (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 := by
        have h' : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) *
            (Real.sqrt (ev i))⁻¹ = 1 := by field_simp [hne]
        rwa [hsq] at h'
      exact_mod_cast hcalc
    calc (U * D_is * Uᴴ) * (U * D_c * Uᴴ) * (U * D_is * Uᴴ)
        = U * D_is * (Uᴴ * U) * D_c * (Uᴴ * U) * D_is * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D_is * D_c * D_is) * Uᴴ := by
          rw [hU_U', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hU_U]
  have hM_contr : LoewnerLE ((invSqrtC * S) * (invSqrtC * S)ᴴ) 1 := by
    have : (invSqrtC * S) * (invSqrtC * S)ᴴ = invSqrtC * P * invSqrtCᴴ := by
      rw [Matrix.conjTranspose_mul, hS_herm.eq]
      calc (invSqrtC * S) * (S * invSqrtCᴴ)
          = invSqrtC * (S * S) * invSqrtCᴴ := by simp only [Matrix.mul_assoc]
        _ = invSqrtC * P * invSqrtCᴴ := by rw [hSS]
    rw [this, ← hreg_cancel]
    exact loewnerLE_conjTranspose_mul_mul hP_le_reg invSqrtC
  have : (invSqrtC * S)ᴴ * (invSqrtC * S) = S * invC * S := by
    rw [Matrix.conjTranspose_mul, hinvSqrt_herm, hS_herm.eq]
    calc (S * invSqrtC) * (invSqrtC * S)
        = S * (invSqrtC * invSqrtC) * S := by simp only [Matrix.mul_assoc]
      _ = S * invC * S := by rw [hinvSqrt_sq]
  rw [← this]
  exact contraction_conjTranspose_mul_self hM_contr

private lemma norm_sv_exp_boundary {idx : Type*} [Fintype idx] [DecidableEq idx]
    {UM VM : Matrix idx idx ℂ}
    (hUM_U : UM * UMᴴ = 1) (hUM_U' : UMᴴ * UM = 1) (hVM_U' : VMᴴ * VM = 1)
    {τ : idx → ℝ} (hτ_nn : ∀ j, 0 ≤ τ j)
    {s : ℝ} (hs_pos : 0 < s) (hτ_sum : ∑ j : idx, (τ j) ^ (2 / s) = 1) :
    let BM : ℂ → Matrix idx idx ℂ := fun w =>
      UM * diagonal (fun j =>
        if τ j = 0 then 0 else Complex.exp (((Real.log (τ j) / s : ℝ) : ℂ) * w)) * VMᴴ
    (∀ t : ℝ, LoewnerLE (BM (Complex.I * (t : ℂ)) * (BM (Complex.I * (t : ℂ)))ᴴ) 1) ∧
    (∀ t : ℝ, ((BM (1 + Complex.I * (t : ℂ)))ᴴ * BM (1 + Complex.I * (t : ℂ))).trace.re = 1) := by
  intro BM
  have hr_pos : 0 < 2 / s := div_pos two_pos hs_pos
  constructor
  · intro t
    dsimp only [BM]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc VMᴴ VM, hVM_U', Matrix.one_mul]
    have hD_le : LoewnerLE (diagonal (fun j =>
        if τ j = 0 then (0 : ℂ) else
          Complex.exp (((Real.log (τ j) / s : ℝ) : ℂ) * (Complex.I * (t : ℂ)))) *
        diagonal (star fun j =>
        if τ j = 0 then (0 : ℂ) else
          Complex.exp (((Real.log (τ j) / s : ℝ) : ℂ) * (Complex.I * (t : ℂ))))) 1 := by
      rw [Matrix.diagonal_mul_diagonal, LoewnerLE, ← Matrix.diagonal_one]
      have hsub : diagonal (fun _ : idx => (1 : ℂ)) - diagonal (fun j =>
          (if τ j = 0 then (0 : ℂ) else
            Complex.exp (((Real.log (τ j) / s : ℝ) : ℂ) * (Complex.I * (t : ℂ)))) *
          (star fun j => if τ j = 0 then (0 : ℂ) else
            Complex.exp (((Real.log (τ j) / s : ℝ) : ℂ) * (Complex.I * (t : ℂ)))) j) =
          diagonal (fun j => if τ j = 0 then (1 : ℂ) else 0) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Pi.star_apply]
          by_cases hτ0 : τ i = 0
          · simp [hτ0]
          · simp only [hτ0, ↓reduceIte, RCLike.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.norm_exp]
            have hre0 : (((Real.log (τ i) / s : ℝ) : ℂ) * (Complex.I * (t : ℂ))).re = 0 := by simp
            rw [hre0, Real.exp_zero]
            norm_num
        · simp [hij]
      rw [hsub, Matrix.posSemidef_diagonal_iff]
      intro j; split_ifs <;> norm_num
    have hconj := loewnerLE_conjTranspose_mul_mul hD_le UM
    rw [Matrix.mul_one, hUM_U] at hconj
    simpa only [Matrix.mul_assoc] using hconj
  · intro t
    dsimp only [BM]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UMᴴ UM, hUM_U', Matrix.one_mul]
    rw [Matrix.trace_mul_comm VM, Matrix.mul_assoc, Matrix.mul_assoc, hVM_U', Matrix.mul_one,
      Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum,
      Pi.star_apply]
    rw [← hτ_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hτ0 : τ j = 0
    · simp [hτ0, Real.zero_rpow hr_pos.ne']
    · have hτ_pos : 0 < τ j := lt_of_le_of_ne (hτ_nn j) (Ne.symm hτ0)
      simp only [hτ0, ↓reduceIte, RCLike.star_def]
      rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp,
        Complex.ofReal_re]
      have hre : (((Real.log (τ j) / s : ℝ) : ℂ) * (1 + Complex.I * (t : ℂ))).re =
          Real.log (τ j) / s := by simp
      rw [hre, ← Real.exp_nat_mul]
      have hexp_eq : (2 : ℕ) * (Real.log (τ j) / s) = Real.log (τ j) * (2 / s) := by
        push_cast; ring
      rw [hexp_eq, Real.rpow_def_of_pos hτ_pos]

/-- Single-copy four-corner Hadamard Three-Lines bound on subnormalized joint-exponent fidelity:
for any `0 ≤ P ≤ α C, Tr P ≤ 1`, `0 ≤ Q ≤ β D, Tr Q ≤ 1` (`α, β > 0`), and `w = (u, v) ∈ [0, 1]^2`,
* if `u + v = 0`, `F(P, Q)^2 ≤ opNormSq (Π_C * Π_D)`;
* if `u + v > 0`, `F(P, Q)^2 ≤ α^u * β^v * (schattenSum (C^{u/2} D^{v/2}) (2 / (u + v)))^(u + v)`. -/
theorem rootFidelity_sq_le_four_corner_spectral {idx : Type*} [Fintype idx] [DecidableEq idx]
    {C D P Q : Matrix idx idx ℂ}
    (hC : C.PosSemidef) (hD : D.PosSemidef)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hPC : LoewnerLE P ((α : ℂ) • C)) (hQD : LoewnerLE Q ((β : ℂ) • D))
    (hPtr : P.trace.re ≤ 1) (hQtr : Q.trace.re ≤ 1)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (rootFidelity P Q) ^ 2 ≤
      if u + v ≤ 0 then
        opNormSq (supportProj C hC * supportProj D hD)
      else
        α ^ u * β ^ v *
          (schattenSum (psdRpow C hC (u / 2) * psdRpow D hD (v / 2)) (2 / (u + v))) ^ (u + v) := by
  obtain ⟨SP, hSP_eq⟩ : ∃ SP : Matrix idx idx ℂ, SP = CFC.sqrt P := ⟨_, rfl⟩
  obtain ⟨SQ, hSQ_eq⟩ : ∃ SQ : Matrix idx idx ℂ, SQ = CFC.sqrt Q := ⟨_, rfl⟩
  have hSP_psd : SP.PosSemidef := by
    rw [hSP_eq]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hSQ_psd : SQ.PosSemidef := by
    rw [hSQ_eq]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hSP_herm : SP.IsHermitian := hSP_psd.isHermitian
  have hSQ_herm : SQ.IsHermitian := hSQ_psd.isHermitian
  have hSPP : SP * SP = P := by
    rw [hSP_eq]; exact CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hSQQ : SQ * SQ = Q := by
    rw [hSQ_eq]; exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  obtain ⟨U_pol, hUpol_mem, hpolar⟩ := exists_unitary_polar_decomp (SQ * SP)
  have hMM : (SQ * SP)ᴴ * (SQ * SP) = SP * Q * SP := by
    rw [Matrix.conjTranspose_mul, hSP_herm.eq, hSQ_herm.eq]
    calc (SP * SQ) * (SQ * SP) = SP * (SQ * SQ) * SP := by simp only [Matrix.mul_assoc]
      _ = SP * Q * SP := by rw [hSQQ]
  have hR_psd : (CFC.sqrt (SP * Q * SP)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_herm : (CFC.sqrt (SP * Q * SP)).IsHermitian := hR_psd.isHermitian
  have hpolar' : SP * SQ = CFC.sqrt (SP * Q * SP) * U_polᴴ := by
    have h1 : SQ * SP = U_pol * CFC.sqrt (SP * Q * SP) := by rw [← hMM]; exact hpolar
    have h2 := congr_arg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSP_herm.eq, hSQ_herm.eq,
      hR_herm.eq] at h2
  let W := U_pol
  have hW_mem : W ∈ Matrix.unitaryGroup idx ℂ := hUpol_mem
  have hWW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hF_eq_tr : rootFidelity P Q = ‖(W * SP * SQ).trace‖ := by
    have h1 : (W * SP * SQ).trace = (CFC.sqrt (SP * Q * SP)).trace := by
      rw [Matrix.mul_assoc W SP SQ, hpolar', Matrix.trace_mul_comm W (_ * U_polᴴ),
        Matrix.mul_assoc]
      change (CFC.sqrt (SP * Q * SP) * (Wᴴ * W)).trace = _
      rw [hWW, Matrix.mul_one]
    have hreal : (CFC.sqrt (SP * Q * SP)).trace = ((rootFidelity P Q : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hSP_eq]; rfl
      · simp [posSemidef_trace_im_zero hR_psd]
    rw [h1, hreal, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg P Q)]
  have hSP_supp : SP * supportProj C hC = SP := by
    rw [hSP_eq]; exact (sqrt_mul_supportProj_of_loewnerLE hP hC (le_of_lt hα) hPC).1
  have hSQ_supp : supportProj D hD * SQ = SQ := by
    rw [hSQ_eq]; exact (sqrt_mul_supportProj_of_loewnerLE hQ hD (le_of_lt hβ) hQD).2
  by_cases huv0 : u + v ≤ 0
  · simp only [huv0, ↓reduceIte]
    rw [hF_eq_tr]
    obtain ⟨projC, hprojC_eq⟩ : ∃ projC : Matrix idx idx ℂ, projC = supportProj C hC := ⟨_, rfl⟩
    obtain ⟨projD, hprojD_eq⟩ : ∃ projD : Matrix idx idx ℂ, projD = supportProj D hD := ⟨_, rfl⟩
    rw [← hprojC_eq, ← hprojD_eq]
    rw [← hprojC_eq] at hSP_supp
    rw [← hprojD_eq] at hSQ_supp
    have hprod_eq : W * SP * SQ = (W * SP) * ((projC * projD) * SQ) := by
      calc W * SP * SQ = W * (SP * projC) * (projD * SQ) := by rw [hSP_supp, hSQ_supp]
        _ = (W * SP) * ((projC * projD) * SQ) := by simp only [Matrix.mul_assoc]
    rw [hprod_eq]
    have hcs := norm_trace_mul_sq_le_hs (W * SP) ((projC * projD) * SQ)
    have hA_tr : ((W * SP)ᴴ * (W * SP)).trace.re ≤ 1 := by
      have h1 := hs_norm_mul_contraction_left_le W SP
        (by rw [hWW]; exact loewnerLE_refl 1)
      rw [hSP_herm.eq, hSPP] at h1
      exact le_trans h1 hPtr
    have hB_tr : (((projC * projD) * SQ)ᴴ * ((projC * projD) * SQ)).trace.re ≤
        opNormSq (projC * projD) := by
      have hEq : ((projC * projD) * SQ)ᴴ * ((projC * projD) * SQ) =
          SQ * ((projC * projD)ᴴ * (projC * projD)) * SQ := by
        rw [Matrix.conjTranspose_mul, hSQ_herm.eq]
        simp only [Matrix.mul_assoc]
      rw [hEq]
      have hle := loewnerLE_conjTranspose_mul_mul (opNormSq_bound_loewner (projC * projD)) SQᴴ
      rw [Matrix.conjTranspose_conjTranspose] at hle
      have htr_le := loewnerLE_trace_re hle
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSQ_herm.eq, hSQQ,
        Matrix.trace_smul, smul_eq_mul] at htr_le
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr_le
      exact le_trans htr_le (mul_le_of_le_one_right (opNormSq_nonneg _) hQtr)
    have hnnA : 0 ≤ ((W * SP)ᴴ * (W * SP)).trace.re :=
      posSemidef_trace_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
    have hnnB : 0 ≤ (((projC * projD) * SQ)ᴴ * ((projC * projD) * SQ)).trace.re :=
      posSemidef_trace_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
    calc ‖(W * SP * (projC * projD * SQ)).trace‖ ^ 2
        ≤ ((W * SP)ᴴ * (W * SP)).trace.re *
            (((projC * projD) * SQ)ᴴ * ((projC * projD) * SQ)).trace.re := hcs
      _ ≤ 1 * opNormSq (projC * projD) := mul_le_mul hA_tr hB_tr hnnB zero_le_one
      _ = opNormSq (projC * projD) := one_mul _
  · simp only [huv0, ↓reduceIte]
    have huv_pos : 0 < u + v := not_le.mp huv0
    let M_uv := psdRpow C hC (u / 2) * psdRpow D hD (v / 2)
    let r := 2 / (u + v)
    have hr_pos : 0 < r := div_pos two_pos huv_pos
    let Sr := schattenSum M_uv r
    have hSr_nn : 0 ≤ Sr := Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (singularValues_nonneg M_uv i) r
    by_cases hSr0 : Sr = 0
    · -- If `Sr = 0`, every singular value of `M_uv` is `0`, so `M_uv = 0`, hence
      -- `SP * SQ = (SP * C^{-u/2}) * M_uv * (D^{-v/2} * SQ) = 0`, so `F(P, Q) = 0`!
      have hσ0 : ∀ i : idx, singularValues M_uv i = 0 := by
        intro i
        have hsum0 : ∑ j : idx, (singularValues M_uv j) ^ r = 0 := hSr0
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Real.rpow_nonneg (singularValues_nonneg M_uv j) r)).mp hsum0 i
          (Finset.mem_univ i)
        by_contra hne
        have hpos : 0 < singularValues M_uv i :=
          lt_of_le_of_ne (singularValues_nonneg M_uv i) (Ne.symm hne)
        linarith [Real.rpow_pos_of_pos hpos r]
      obtain ⟨UM, _, VM, _, hM_svd⟩ := exists_svd M_uv
      have hM0 : M_uv = 0 := by
        rw [hM_svd]
        have : diagonal (fun i => ((singularValues M_uv i : ℝ) : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, hσ0]
        rw [this, Matrix.mul_zero, Matrix.zero_mul]
      have hC_cancel : psdRpow C hC (-(u / 2)) * psdRpow C hC (u / 2) = supportProj C hC := by
        rw [psdRpow_mul_psdRpow, neg_add_cancel, psdRpow_zero_eq_supportProj]
      have hD_cancel : psdRpow D hD (v / 2) * psdRpow D hD (-(v / 2)) = supportProj D hD := by
        rw [psdRpow_mul_psdRpow, add_neg_cancel, psdRpow_zero_eq_supportProj]
      have hSPSQ0 : SP * SQ = 0 := by
        calc SP * SQ = (SP * supportProj C hC) * (supportProj D hD * SQ) := by
              rw [hSP_supp, hSQ_supp]
          _ = SP * psdRpow C hC (-(u / 2)) * M_uv * psdRpow D hD (-(v / 2)) * SQ := by
              dsimp only [M_uv]
              rw [← hC_cancel, ← hD_cancel]
              simp [Matrix.mul_assoc]
          _ = 0 := by rw [hM0]; simp
      rw [hF_eq_tr, Matrix.mul_assoc W SP SQ, hSPSQ0, Matrix.mul_zero, Matrix.trace_zero,
        norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hα) u)
        (Real.rpow_nonneg (le_of_lt hβ) v))
        (Real.rpow_nonneg hSr_nn (u + v))
    · have hSr_pos : 0 < Sr := lt_of_le_of_ne hSr_nn (Ne.symm hSr0)
      let S₀ := Sr ^ (1 / r)
      have hS₀_pos : 0 < S₀ := Real.rpow_pos_of_pos hSr_pos _
      -- Normalized singular values `τ_j = σ_j(M_uv) / S₀` satisfy `∑_j τ_j^r = 1`!
      obtain ⟨UM, hUM_mem, VM, hVM_mem, hM_svd⟩ := exists_svd M_uv
      obtain ⟨τ, hτ_def⟩ : ∃ τ : idx → ℝ, ∀ j, τ j = singularValues M_uv j / S₀ :=
        ⟨fun j => singularValues M_uv j / S₀, fun _ => rfl⟩
      have hτ_nn : ∀ j, 0 ≤ τ j := fun j => by
        rw [hτ_def j]; exact div_nonneg (singularValues_nonneg M_uv j) (le_of_lt hS₀_pos)
      have hτ_sum : ∑ j : idx, (τ j) ^ r = 1 := by
        have hS₀_r : S₀ ^ r = Sr := by
          dsimp only [S₀]
          rw [← Real.rpow_mul hSr_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
        have hdiv : ∀ j : idx, (τ j) ^ r = (singularValues M_uv j) ^ r / Sr := by
          intro j
          rw [hτ_def j, Real.div_rpow (singularValues_nonneg M_uv j) (le_of_lt hS₀_pos), hS₀_r]
        simp_rw [hdiv, ← Finset.sum_div]
        exact div_self hSr_pos.ne'
      have hτ_le_one : ∀ j : idx, τ j ≤ 1 := by
        intro j
        have hj_r : (τ j) ^ r ≤ 1 := by
          rw [← hτ_sum]
          exact Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hτ_nn k) r) (Finset.mem_univ j)
        by_contra hgt
        have hgt1 : 1 < τ j := not_le.mp hgt
        have : 1 < (τ j) ^ r := Real.one_lt_rpow hgt1 hr_pos
        linarith
      -- Positive definite regularized eigenvalue lists for `α C̃` and `β D̃`:
      obtain ⟨UC, hUC_mem, hUC_eq⟩ : ∃ UC ∈ Matrix.unitaryGroup idx ℂ,
          UC = (hC.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) :=
        ⟨_, hC.isHermitian.eigenvectorUnitary.2, rfl⟩
      obtain ⟨evC, hevC_def⟩ : ∃ evC : idx → ℝ, ∀ i, evC i =
          α * (if 0 < hC.isHermitian.eigenvalues i then hC.isHermitian.eigenvalues i else 1) :=
        ⟨_, fun _ => rfl⟩
      have hevC_pos : ∀ i, 0 < evC i := by
        intro i; rw [hevC_def i]; apply mul_pos hα; split_ifs with h <;> linarith
      obtain ⟨UD, hUD_mem, hUD_eq⟩ : ∃ UD ∈ Matrix.unitaryGroup idx ℂ,
          UD = (hD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) :=
        ⟨_, hD.isHermitian.eigenvectorUnitary.2, rfl⟩
      obtain ⟨evD, hevD_def⟩ : ∃ evD : idx → ℝ, ∀ k, evD k =
          β * (if 0 < hD.isHermitian.eigenvalues k then hD.isHermitian.eigenvalues k else 1) :=
        ⟨_, fun _ => rfl⟩
      have hevD_pos : ∀ k, 0 < evD k := by
        intro k; rw [hevD_def k]; apply mul_pos hβ; split_ifs with h <;> linarith
      -- Define complex matrix factors `AC(z₁), BM(w), CD(z₂)`:
      let AC : ℂ → Matrix idx idx ℂ := fun z₁ =>
        W * SP * UC *
          diagonal (fun i => Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * z₁)) * UCᴴ
      let BM : ℂ → Matrix idx idx ℂ := fun w =>
        UM * diagonal (fun j =>
          if τ j = 0 then 0 else Complex.exp (((Real.log (τ j) / (u + v) : ℝ) : ℂ) * w)) * VMᴴ
      let CD : ℂ → Matrix idx idx ℂ := fun z₂ =>
        UD * diagonal (fun k => Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * z₂)) *
          UDᴴ * SQ
      let G : ℂ → ℂ → ℂ := fun z₁ z₂ => (AC z₁ * BM (z₁ + z₂) * CD z₂).trace
      -- Verify boundary properties of `AC`, `CD`, and `BM`:
      have hUC_U : UC * UCᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUC_mem
      have hUC_U' : UCᴴ * UC = 1 := Matrix.mem_unitaryGroup_iff'.mp hUC_mem
      have hUD_U : UD * UDᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUD_mem
      have hUD_U' : UDᴴ * UD = 1 := Matrix.mem_unitaryGroup_iff'.mp hUD_mem
      have hUM_U : UM * UMᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUM_mem
      have hUM_U' : UMᴴ * UM = 1 := Matrix.mem_unitaryGroup_iff'.mp hUM_mem
      have hVM_U : VM * VMᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVM_mem
      have hVM_U' : VMᴴ * VM = 1 := Matrix.mem_unitaryGroup_iff'.mp hVM_mem
      -- 1) `Re z₁ = 0`: `AC(i t₁)` has HS norm squared `≤ 1`
      have hAC_hs : ∀ t₁ : ℝ, ((AC (Complex.I * (t₁ : ℂ)))ᴴ *
          AC (Complex.I * (t₁ : ℂ))).trace.re ≤ 1 := by
        intro t₁
        let K₁ := UC * diagonal (fun i =>
          Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ)))) * UCᴴ
        have hK₁_unit : K₁ * K₁ᴴ = 1 := by
          dsimp only [K₁]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UCᴴ UC, hUC_U', Matrix.one_mul]
          have hdiag1 : ∀ i : idx,
              Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ))) *
              star (Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ)))) = 1 := by
            intro i
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
            have hre0 : ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ))).re = 0 := by
              simp
            rw [hre0, Real.exp_zero]
            norm_num
          have hDmul : diagonal (fun i =>
                Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ)))) *
              (diagonal (star fun i =>
                Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ)))) * UCᴴ) =
              UCᴴ := by
            rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
            have : (diagonal fun i =>
                Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ))) *
                (star fun i =>
                  Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (Complex.I * (t₁ : ℂ)))) i) = 1 := by
              rw [← Matrix.diagonal_one]
              exact Matrix.diagonal_eq_diagonal_iff.mpr hdiag1
            rw [this, Matrix.one_mul]
          rw [hDmul, hUC_U]
        have hAC_eq : AC (Complex.I * (t₁ : ℂ)) = (W * SP) * K₁ := by
          simp [AC, K₁, Matrix.mul_assoc]
        rw [hAC_eq]
        refine le_trans (hs_norm_mul_contraction_right_le (W * SP) K₁
          (by rw [hK₁_unit]; exact loewnerLE_refl 1)) ?_
        have h1 := hs_norm_mul_contraction_left_le W SP (by rw [hWW]; exact loewnerLE_refl 1)
        rw [hSP_herm.eq, hSPP] at h1
        exact le_trans h1 hPtr
      -- 2) `Re z₂ = 0`: `CD(i t₂)` has HS norm squared `≤ 1`
      have hCD_hs : ∀ t₂ : ℝ, ((CD (Complex.I * (t₂ : ℂ)))ᴴ *
          CD (Complex.I * (t₂ : ℂ))).trace.re ≤ 1 := by
        intro t₂
        let K₂ := UD * diagonal (fun k =>
          Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))) * UDᴴ
        have hK₂_unit : K₂ᴴ * K₂ = 1 := by
          dsimp only [K₂]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UDᴴ UD, hUD_U', Matrix.one_mul]
          have hdiag1 : ∀ k : idx,
              star (Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))) *
              Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ))) = 1 := by
            intro k
            rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.norm_exp]
            have hre0 : ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ))).re = 0 := by
              simp
            rw [hre0, Real.exp_zero]
            norm_num
          have hDmul : diagonal (star fun k =>
                Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))) *
              (diagonal (fun k =>
                Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))) * UDᴴ) =
              UDᴴ := by
            rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
            have : (diagonal fun k =>
                (star fun k =>
                  Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))) k *
                Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))) = 1 := by
              rw [← Matrix.diagonal_one]
              exact Matrix.diagonal_eq_diagonal_iff.mpr hdiag1
            rw [this, Matrix.one_mul]
          rw [hDmul, hUD_U]
        have hCD_eq : CD (Complex.I * (t₂ : ℂ)) = K₂ * SQ := by
          simp [CD, K₂, Matrix.mul_assoc]
        rw [hCD_eq]
        refine le_trans (hs_norm_mul_contraction_left_le K₂ SQ
          (by rw [hK₂_unit]; exact loewnerLE_refl 1)) ?_
        rw [hSQ_herm.eq, hSQQ]
        exact hQtr
      -- 3) `Re z₁ = 1`: `AC(1 + i t₁)` is a contraction (`AC * ACᴴ ≤ 1` and `ACᴴ * AC ≤ 1`)
      have hAC_contr : ∀ t₁ : ℝ, LoewnerLE ((AC (1 + Complex.I * (t₁ : ℂ)))ᴴ *
          AC (1 + Complex.I * (t₁ : ℂ))) 1 ∧
          LoewnerLE (AC (1 + Complex.I * (t₁ : ℂ)) *
          (AC (1 + Complex.I * (t₁ : ℂ)))ᴴ) 1 := by
        intro t₁
        suffices houter : LoewnerLE (AC (1 + Complex.I * (t₁ : ℂ)) *
            (AC (1 + Complex.I * (t₁ : ℂ)))ᴴ) 1 by
          exact ⟨contraction_conjTranspose_mul_self houter, houter⟩
        let invC := UC * diagonal (fun i => (((evC i)⁻¹ : ℝ) : ℂ)) * UCᴴ
        have h_mid : (UC * diagonal (fun i =>
              Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₁ : ℂ)))) * UCᴴ) *
            (UC * diagonal (fun i =>
              Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₁ : ℂ)))) * UCᴴ)ᴴ =
            invC := by
          let D₁ := diagonal (fun i =>
            Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₁ : ℂ))))
          have hDD : D₁ * D₁ᴴ = diagonal (fun i => (((evC i)⁻¹ : ℝ) : ℂ)) := by
            dsimp only [D₁]
            rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
            refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
            rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.norm_exp]
            have hre : ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₁ : ℂ))).re =
                -(Real.log (evC i) / 2) := by simp
            rw [hre]
            norm_cast
            rw [← Real.exp_nat_mul]
            have : (2 : ℕ) * -(Real.log (evC i) / 2) = -Real.log (evC i) := by push_cast; ring
            rw [this, Real.exp_neg, Real.exp_log (hevC_pos i)]
          change (UC * D₁ * UCᴴ) * (UC * D₁ * UCᴴ)ᴴ = invC
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc (UC * D₁ * UCᴴ) * (UC * (D₁ᴴ * UCᴴ))
              = UC * D₁ * (UCᴴ * UC) * D₁ᴴ * UCᴴ := by simp only [Matrix.mul_assoc]
            _ = UC * (D₁ * D₁ᴴ) * UCᴴ := by rw [hUC_U', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = invC := by dsimp only [invC]; rw [hDD]
        have h_prod : AC (1 + Complex.I * (t₁ : ℂ)) * (AC (1 + Complex.I * (t₁ : ℂ)))ᴴ =
            W * (SP * invC * SP) * Wᴴ := by
          obtain ⟨E₁, hE₁_eq⟩ : ∃ E₁ : Matrix idx idx ℂ, E₁ = UC * diagonal (fun i =>
            Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₁ : ℂ)))) * UCᴴ :=
            ⟨_, rfl⟩
          rw [← hE₁_eq] at h_mid
          have hAC1 : AC (1 + Complex.I * (t₁ : ℂ)) = W * SP * E₁ := by
            dsimp only [AC]; rw [hE₁_eq]; simp only [Matrix.mul_assoc]
          rw [hAC1, Matrix.conjTranspose_mul (W * SP) E₁, Matrix.conjTranspose_mul W SP,
            hSP_herm.eq]
          calc (W * SP * E₁) * (E₁ᴴ * (SP * Wᴴ))
              = W * (SP * (E₁ * E₁ᴴ) * SP) * Wᴴ := by simp only [Matrix.mul_assoc]
            _ = W * (SP * invC * SP) * Wᴴ := by rw [h_mid]
        rw [h_prod]
        have hC_spec : C = UC * diagonal (fun i => ((hC.isHermitian.eigenvalues i : ℝ) : ℂ)) * UCᴴ := by
          have h := hC.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at h
          have hst : star (hC.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
              (hC.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
          rw [hst, ← hUC_eq] at h
          exact h
        have hM_dual : LoewnerLE (SP * invC * SP) 1 :=
          reg_inv_loewner_contraction hC.eigenvalues_nonneg hC_spec hα hPC
            hSP_herm hSPP hUC_U hUC_U' evC hevC_def
        refine loewnerLE_trans (loewnerLE_conjTranspose_mul_mul hM_dual W) ?_
        rw [Matrix.mul_one, hWW']
        exact loewnerLE_refl 1
      -- 4) `Re z₂ = 1`: `CD(1 + i t₂)` is a contraction (`CDᴴ * CD ≤ 1` and `CD * CDᴴ ≤ 1`)
      have hCD_contr : ∀ t₂ : ℝ, LoewnerLE ((CD (1 + Complex.I * (t₂ : ℂ)))ᴴ *
          CD (1 + Complex.I * (t₂ : ℂ))) 1 ∧
          LoewnerLE (CD (1 + Complex.I * (t₂ : ℂ)) *
          (CD (1 + Complex.I * (t₂ : ℂ)))ᴴ) 1 := by
        intro t₂
        suffices hinner : LoewnerLE ((CD (1 + Complex.I * (t₂ : ℂ)))ᴴ *
            CD (1 + Complex.I * (t₂ : ℂ))) 1 by
          obtain ⟨M₂, hM₂_eq⟩ : ∃ M₂ : Matrix idx idx ℂ, M₂ = CD (1 + Complex.I * (t₂ : ℂ)) :=
            ⟨_, rfl⟩
          rw [← hM₂_eq] at hinner ⊢
          have hinner' : LoewnerLE (M₂ᴴ * (M₂ᴴ)ᴴ) 1 := by
            rwa [Matrix.conjTranspose_conjTranspose]
          have houter := contraction_conjTranspose_mul_self hinner'
          rw [Matrix.conjTranspose_conjTranspose] at houter
          exact ⟨hinner, houter⟩
        let invD := UD * diagonal (fun k => (((evD k)⁻¹ : ℝ) : ℂ)) * UDᴴ
        have h_mid : (UD * diagonal (fun k =>
              Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₂ : ℂ)))) * UDᴴ)ᴴ *
            (UD * diagonal (fun k =>
              Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₂ : ℂ)))) * UDᴴ) =
            invD := by
          let D₂ := diagonal (fun k =>
            Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₂ : ℂ))))
          have hDD : D₂ᴴ * D₂ = diagonal (fun k => (((evD k)⁻¹ : ℝ) : ℂ)) := by
            dsimp only [D₂]
            rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
            refine Matrix.diagonal_eq_diagonal_iff.mpr fun k => ?_
            rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.norm_exp]
            have hre : ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₂ : ℂ))).re =
                -(Real.log (evD k) / 2) := by simp
            rw [hre]
            norm_cast
            rw [← Real.exp_nat_mul]
            have : (2 : ℕ) * -(Real.log (evD k) / 2) = -Real.log (evD k) := by push_cast; ring
            rw [this, Real.exp_neg, Real.exp_log (hevD_pos k)]
          change (UD * D₂ * UDᴴ)ᴴ * (UD * D₂ * UDᴴ) = invD
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          calc (UD * (D₂ᴴ * UDᴴ)) * (UD * D₂ * UDᴴ)
              = UD * D₂ᴴ * (UDᴴ * UD) * D₂ * UDᴴ := by simp only [Matrix.mul_assoc]
            _ = UD * (D₂ᴴ * D₂) * UDᴴ := by rw [hUD_U', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = invD := by dsimp only [invD]; rw [hDD]
        have h_prod : (CD (1 + Complex.I * (t₂ : ℂ)))ᴴ * CD (1 + Complex.I * (t₂ : ℂ)) =
            SQ * invD * SQ := by
          obtain ⟨E₂, hE₂_eq⟩ : ∃ E₂ : Matrix idx idx ℂ, E₂ = UD * diagonal (fun k =>
            Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (1 + Complex.I * (t₂ : ℂ)))) * UDᴴ :=
            ⟨_, rfl⟩
          rw [← hE₂_eq] at h_mid
          have hCD1 : CD (1 + Complex.I * (t₂ : ℂ)) = E₂ * SQ := by
            dsimp only [CD]; rw [hE₂_eq]
          rw [hCD1, Matrix.conjTranspose_mul E₂ SQ, hSQ_herm.eq]
          calc (SQ * E₂ᴴ) * (E₂ * SQ)
              = SQ * (E₂ᴴ * E₂) * SQ := by simp only [Matrix.mul_assoc]
            _ = SQ * invD * SQ := by rw [h_mid]
        rw [h_prod]
        have hD_spec : D = UD * diagonal (fun k => ((hD.isHermitian.eigenvalues k : ℝ) : ℂ)) * UDᴴ := by
          have h := hD.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at h
          have hst : star (hD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
              (hD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
          rw [hst, ← hUD_eq] at h
          exact h
        exact reg_inv_loewner_contraction hD.eigenvalues_nonneg hD_spec hβ hQD
          hSQ_herm hSQQ hUD_U hUD_U' evD hevD_def
      -- 5) Properties of `BM(w)` at `Re w = 0`, `Re w = 1`:
      obtain ⟨hBM_contr0, hBM_hs1⟩ :=
        norm_sv_exp_boundary hUM_U hUM_U' hVM_U' hτ_nn huv_pos hτ_sum
      -- Now establish the four corner bounds `‖G(z₁, z₂)‖ ≤ 1`!
      -- Corner (0, 0):
      have hCorner00 : ∀ t₁ t₂ : ℝ,
          ‖G (Complex.I * (t₁ : ℂ)) (Complex.I * (t₂ : ℂ))‖ ≤ 1 := by
        intro t₁ t₂
        dsimp only [G]
        have hw_sum : Complex.I * (t₁ : ℂ) + Complex.I * (t₂ : ℂ) =
            Complex.I * (((t₁ + t₂ : ℝ) : ℂ)) := by push_cast; ring
        rw [hw_sum]
        have hcs := norm_trace_mul_sq_le_hs
          (AC (Complex.I * (t₁ : ℂ)) * BM (Complex.I * (((t₁ + t₂ : ℝ) : ℂ))))
          (CD (Complex.I * (t₂ : ℂ)))
        have h1 := le_trans (hs_norm_mul_contraction_right_le _ _ (hBM_contr0 (t₁ + t₂)))
          (hAC_hs t₁)
        have h2 := hCD_hs t₂
        have hsq : ‖(AC (Complex.I * (t₁ : ℂ)) * BM (Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) *
            CD (Complex.I * (t₂ : ℂ))).trace‖ ^ 2 ≤ 1 := by
          calc _ ≤ _ := hcs
            _ ≤ 1 * 1 := mul_le_mul h1 h2
                (posSemidef_trace_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [norm_nonneg (AC (Complex.I * (t₁ : ℂ)) *
          BM (Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (Complex.I * (t₂ : ℂ))).trace]
      -- Corner (1, 0):
      have hCorner10 : ∀ t₁ t₂ : ℝ,
          ‖G (1 + Complex.I * (t₁ : ℂ)) (Complex.I * (t₂ : ℂ))‖ ≤ 1 := by
        intro t₁ t₂
        dsimp only [G]
        have hw_sum : (1 + Complex.I * (t₁ : ℂ)) + Complex.I * (t₂ : ℂ) =
            1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ)) := by push_cast; ring
        rw [hw_sum]
        have hcs := norm_trace_mul_sq_le_hs
          (AC (1 + Complex.I * (t₁ : ℂ)) * BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))))
          (CD (Complex.I * (t₂ : ℂ)))
        have h1 : ((AC (1 + Complex.I * (t₁ : ℂ)) * BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))))ᴴ *
            (AC (1 + Complex.I * (t₁ : ℂ)) * BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))))).trace.re ≤ 1 := by
          refine le_trans (hs_norm_mul_contraction_left_le _ _ (hAC_contr t₁).1) ?_
          rw [hBM_hs1 (t₁ + t₂)]
        have h2 := hCD_hs t₂
        have hsq : ‖(AC (1 + Complex.I * (t₁ : ℂ)) * BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) *
            CD (Complex.I * (t₂ : ℂ))).trace‖ ^ 2 ≤ 1 := by
          calc _ ≤ _ := hcs
            _ ≤ 1 * 1 := mul_le_mul h1 h2
                (posSemidef_trace_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [norm_nonneg (AC (1 + Complex.I * (t₁ : ℂ)) *
          BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (Complex.I * (t₂ : ℂ))).trace]
      -- Corner (0, 1):
      have hCorner01 : ∀ t₁ t₂ : ℝ,
          ‖G (Complex.I * (t₁ : ℂ)) (1 + Complex.I * (t₂ : ℂ))‖ ≤ 1 := by
        intro t₁ t₂
        dsimp only [G]
        have hw_sum : Complex.I * (t₁ : ℂ) + (1 + Complex.I * (t₂ : ℂ)) =
            1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ)) := by push_cast; ring
        rw [hw_sum, Matrix.mul_assoc]
        have hcs := norm_trace_mul_sq_le_hs
          (AC (Complex.I * (t₁ : ℂ)))
          (BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (1 + Complex.I * (t₂ : ℂ)))
        have h1 := hAC_hs t₁
        have h2 : ((BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (1 + Complex.I * (t₂ : ℂ)))ᴴ *
            (BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (1 + Complex.I * (t₂ : ℂ)))).trace.re ≤ 1 := by
          refine le_trans (hs_norm_mul_contraction_right_le _ _ (hCD_contr t₂).2) ?_
          rw [hBM_hs1 (t₁ + t₂)]
        have hsq : ‖(AC (Complex.I * (t₁ : ℂ)) *
            (BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (1 + Complex.I * (t₂ : ℂ)))).trace‖ ^ 2 ≤ 1 := by
          calc _ ≤ _ := hcs
            _ ≤ 1 * 1 := mul_le_mul h1 h2
                (posSemidef_trace_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [norm_nonneg (AC (Complex.I * (t₁ : ℂ)) *
          (BM (1 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) * CD (1 + Complex.I * (t₂ : ℂ)))).trace]
      -- Corner (1, 1):
      have hCorner11 : ∀ t₁ t₂ : ℝ,
          ‖G (1 + Complex.I * (t₁ : ℂ)) (1 + Complex.I * (t₂ : ℂ))‖ ≤ 1 := by
        intro t₁ t₂
        dsimp only [G]
        have hw_sum : (1 + Complex.I * (t₁ : ℂ)) + (1 + Complex.I * (t₂ : ℂ)) =
            2 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ)) := by push_cast; ring
        rw [hw_sum]
        -- Factor `BM(2 + i t) = UM * U_phase * diag(τ^r) * UMᴴ * (UM * VMᴴ)`:
        let U_ph : Matrix idx idx ℂ := diagonal (fun j =>
          if τ j = 0 then (1 : ℂ) else
            Complex.exp (((Real.log (τ j) / (u + v) : ℝ) : ℂ) * (Complex.I * (((t₁ + t₂ : ℝ) : ℂ)))))
        have hU_ph_unit : U_phᴴ * U_ph = 1 := by
          dsimp only [U_ph]
          rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          refine Matrix.diagonal_eq_diagonal_iff.mpr fun j => ?_
          rw [Pi.star_apply]
          by_cases hτ0 : τ j = 0
          · simp [hτ0]
          · simp only [hτ0, ↓reduceIte, RCLike.star_def]
            rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
            have hre0 : (((Real.log (τ j) / (u + v) : ℝ) : ℂ) *
                (Complex.I * (((t₁ + t₂ : ℝ) : ℂ)))).re = 0 := by
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im]
              ring
            rw [hre0, Real.exp_zero]
            norm_num
        let R_diag : Matrix idx idx ℂ := UM * diagonal (fun j => (((τ j) ^ r : ℝ) : ℂ)) * UMᴴ
        have hR_diag_psd : R_diag.PosSemidef := by
          refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ UM
          rw [Matrix.posSemidef_diagonal_iff]
          intro j
          exact_mod_cast Real.rpow_nonneg (hτ_nn j) r
        have hR_diag_tr : R_diag.trace.re = 1 := by
          dsimp only [R_diag]
          rw [Matrix.trace_mul_comm (UM * _), ← Matrix.mul_assoc, hUM_U', Matrix.one_mul]
          simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum,
            Complex.ofReal_re]
          exact hτ_sum
        have hBM_fact : BM (2 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) =
            (UM * U_ph * UMᴴ) * R_diag * (UM * VMᴴ) := by
          let D_r := diagonal (fun j => (((τ j) ^ r : ℝ) : ℂ))
          have hDD : diagonal (fun j =>
              if τ j = 0 then (0 : ℂ) else
                Complex.exp (((Real.log (τ j) / (u + v) : ℝ) : ℂ) *
                  (2 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))))) = U_ph * D_r := by
            dsimp only [U_ph, D_r]
            rw [Matrix.diagonal_mul_diagonal]
            refine Matrix.diagonal_eq_diagonal_iff.mpr fun j => ?_
            by_cases hτ0 : τ j = 0
            · simp [hτ0, Real.zero_rpow hr_pos.ne']
            · have hτ_pos : 0 < τ j := lt_of_le_of_ne (hτ_nn j) (Ne.symm hτ0)
              simp only [hτ0, ↓reduceIte]
              have hadd : ((Real.log (τ j) / (u + v) : ℝ) : ℂ) *
                  (2 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) =
                  ((Real.log (τ j) / (u + v) : ℝ) : ℂ) * (Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) +
                  ((Real.log (τ j) * r : ℝ) : ℂ) := by
                dsimp only [r]; push_cast; ring
              rw [hadd, Complex.exp_add, Real.rpow_def_of_pos hτ_pos, Complex.ofReal_exp]
          change UM * _ * VMᴴ = (UM * U_ph * UMᴴ) * (UM * D_r * UMᴴ) * (UM * VMᴴ)
          rw [hDD]
          calc UM * (U_ph * D_r) * VMᴴ
              = UM * U_ph * (UMᴴ * UM) * D_r * (UMᴴ * UM) * VMᴴ := by
                rw [hUM_U', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (UM * U_ph * UMᴴ) * (UM * D_r * UMᴴ) * (UM * VMᴴ) := by
                simp only [Matrix.mul_assoc]
        let W_tot := (UM * VMᴴ) * CD (1 + Complex.I * (t₂ : ℂ)) *
            AC (1 + Complex.I * (t₁ : ℂ)) * (UM * U_ph * UMᴴ)
        have htr_cyc : (AC (1 + Complex.I * (t₁ : ℂ)) *
            BM (2 + Complex.I * (((t₁ + t₂ : ℝ) : ℂ))) *
            CD (1 + Complex.I * (t₂ : ℂ))).trace = (W_tot * R_diag).trace := by
          rw [hBM_fact]
          have h1 := Matrix.trace_mul_comm
            (AC (1 + Complex.I * (t₁ : ℂ)) * (UM * U_ph * UMᴴ) * R_diag)
            ((UM * VMᴴ) * CD (1 + Complex.I * (t₂ : ℂ)))
          dsimp only [W_tot]
          calc (AC (1 + Complex.I * (t₁ : ℂ)) *
                (UM * U_ph * UMᴴ * R_diag * (UM * VMᴴ)) *
                CD (1 + Complex.I * (t₂ : ℂ))).trace
              = ((AC (1 + Complex.I * (t₁ : ℂ)) * (UM * U_ph * UMᴴ) * R_diag) *
                  ((UM * VMᴴ) * CD (1 + Complex.I * (t₂ : ℂ)))).trace := by
                  simp [Matrix.mul_assoc]
            _ = (((UM * VMᴴ) * CD (1 + Complex.I * (t₂ : ℂ))) *
                  (AC (1 + Complex.I * (t₁ : ℂ)) * (UM * U_ph * UMᴴ) * R_diag)).trace := h1
            _ = (W_tot * R_diag).trace := by simp [W_tot, Matrix.mul_assoc]
        rw [htr_cyc]
        -- Show `W_totᴴ * W_tot ≤ 1` from the 4 contractions!
        have hU1_unit : (UM * VMᴴ)ᴴ * (UM * VMᴴ) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UMᴴ UM, hUM_U', Matrix.one_mul, hVM_U]
        have hU2_unit : (UM * U_ph * UMᴴ)ᴴ * (UM * U_ph * UMᴴ) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UMᴴ UM, hUM_U', Matrix.one_mul]
          rw [← Matrix.mul_assoc U_phᴴ U_ph, hU_ph_unit, Matrix.one_mul, hUM_U]
        have h_contr_mul : ∀ {X Y : Matrix idx idx ℂ},
            LoewnerLE (Xᴴ * X) 1 → LoewnerLE (Yᴴ * Y) 1 → LoewnerLE ((X * Y)ᴴ * (X * Y)) 1 := by
          intro X Y hX hY
          have : (X * Y)ᴴ * (X * Y) = Yᴴ * (Xᴴ * X) * Y := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [this]
          have h1 := loewnerLE_conjTranspose_mul_mul hX Yᴴ
          rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_one] at h1
          exact loewnerLE_trans h1 hY
        have hW_tot_contr : LoewnerLE (W_totᴴ * W_tot) 1 := by
          refine h_contr_mul (h_contr_mul (h_contr_mul ?_ (hCD_contr t₂).1) (hAC_contr t₁).1) ?_
          · rw [hU1_unit]; exact loewnerLE_refl 1
          · rw [hU2_unit]; exact loewnerLE_refl 1
        rw [← hR_diag_tr]
        exact norm_trace_contraction_mul_psd_le hW_tot_contr hR_diag_psd
      -- Express `G z₁ z₂` explicitly as a finite exponential sum over `idx × idx × idx`!
      let αC : idx → ℝ := fun i => -(Real.log (evC i) / 2)
      let βM : idx → ℝ := fun j => if τ j = 0 then 0 else Real.log (τ j) / (u + v)
      let γD : idx → ℝ := fun k => -(Real.log (evD k) / 2)
      let K_A : idx → Matrix idx idx ℂ := fun i =>
        Matrix.of fun r c => (W * SP * UC) r i * (UCᴴ) i c
      let K_B : idx → Matrix idx idx ℂ := fun j =>
        if τ j = 0 then 0 else Matrix.of fun r c => UM r j * (VMᴴ) j c
      let K_C : idx → Matrix idx idx ℂ := fun k =>
        Matrix.of fun r c => UD r k * (UDᴴ * SQ) k c
      have hAC_sum : ∀ z₁ : ℂ, AC z₁ =
          ∑ i : idx, Complex.exp ((αC i : ℂ) * z₁) • K_A i := by
        intro z₁
        ext r c
        dsimp only [AC]
        rw [Matrix.mul_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
        dsimp only [K_A, αC]
        rw [Matrix.of_apply, Complex.ofReal_neg]
        ring
      have hBM_sum : ∀ w : ℂ, BM w =
          ∑ j : idx, Complex.exp ((βM j : ℂ) * w) • K_B j := by
        intro w
        ext r c
        dsimp only [BM]
        rw [Matrix.mul_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
        dsimp only [K_B, βM]
        by_cases hτ0 : τ j = 0 <;> simp [hτ0]
        ring
      have hCD_sum : ∀ z₂ : ℂ, CD z₂ =
          ∑ k : idx, Complex.exp ((γD k : ℂ) * z₂) • K_C k := by
        intro z₂
        ext r c
        have hUD_assoc : UD * diagonal (fun k =>
              Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * z₂)) * UDᴴ * SQ =
            (UD * diagonal (fun k =>
              Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * z₂))) * (UDᴴ * SQ) := by
          simp only [Matrix.mul_assoc]
        dsimp only [CD]
        rw [hUD_assoc, Matrix.mul_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
        dsimp only [K_C, γD]
        rw [Matrix.of_apply, Complex.ofReal_neg]
        ring
      let coef : idx × idx × idx → ℂ := fun p =>
        (K_A p.1 * K_B p.2.1 * K_C p.2.2).trace
      have hG_exp : ∀ z₁ z₂ : ℂ, G z₁ z₂ =
          ∑ p : idx × idx × idx, coef p *
            Complex.exp (((αC p.1 + βM p.2.1 : ℝ) : ℂ) * z₁) *
            Complex.exp (((βM p.2.1 + γD p.2.2 : ℝ) : ℂ) * z₂) := by
        intro z₁ z₂
        dsimp only [G]
        rw [hAC_sum z₁, hBM_sum (z₁ + z₂), hCD_sum z₂]
        have hmul1 : (∑ i : idx, Complex.exp ((αC i : ℂ) * z₁) • K_A i) *
            (∑ j : idx, Complex.exp ((βM j : ℂ) * (z₁ + z₂)) • K_B j) =
            ∑ i : idx, ∑ j : idx,
              (Complex.exp ((αC i : ℂ) * z₁) * Complex.exp ((βM j : ℂ) * (z₁ + z₂))) •
                (K_A i * K_B j) := by
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hmul2 : (∑ i : idx, ∑ j : idx,
              (Complex.exp ((αC i : ℂ) * z₁) * Complex.exp ((βM j : ℂ) * (z₁ + z₂))) •
                (K_A i * K_B j)) *
            (∑ k : idx, Complex.exp ((γD k : ℂ) * z₂) • K_C k) =
            ∑ i : idx, ∑ j : idx, ∑ k : idx,
              (Complex.exp ((αC i : ℂ) * z₁) * Complex.exp ((βM j : ℂ) * (z₁ + z₂)) *
                Complex.exp ((γD k : ℂ) * z₂)) • (K_A i * K_B j * K_C k) := by
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hmul1, hmul2]
        simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        change (Complex.exp ((αC i : ℂ) * z₁) * Complex.exp ((βM j : ℂ) * (z₁ + z₂)) *
            Complex.exp ((γD k : ℂ) * z₂)) * coef (i, j, k) =
          coef (i, j, k) *
            Complex.exp (((αC i + βM j : ℝ) : ℂ) * z₁) *
            Complex.exp (((βM j + γD k : ℝ) : ℂ) * z₂)
        rw [mul_add (βM j : ℂ) z₁ z₂, Complex.exp_add]
        have h1 : Complex.exp (((αC i + βM j : ℝ) : ℂ) * z₁) =
            Complex.exp ((αC i : ℂ) * z₁) * Complex.exp ((βM j : ℂ) * z₁) := by
          push_cast; rw [add_mul, Complex.exp_add]
        have h2 : Complex.exp (((βM j + γD k : ℝ) : ℂ) * z₂) =
            Complex.exp ((βM j : ℂ) * z₂) * Complex.exp ((γD k : ℂ) * z₂) := by
          push_cast; rw [add_mul, Complex.exp_add]
        rw [h1, h2]
        ring
      -- Step A: Apply 1D Hadamard in `z₁` for `z₂ = i t₂` and for `z₂ = 1 + i t₂`:
      have hGu0 : ∀ t₂ : ℝ, ‖G (u : ℂ) (Complex.I * (t₂ : ℂ))‖ ≤ 1 := by
        intro t₂
        let c₁ : idx × idx × idx → ℂ := fun p =>
          coef p * Complex.exp (((βM p.2.1 + γD p.2.2 : ℝ) : ℂ) * (Complex.I * (t₂ : ℂ)))
        have hEq : ∀ z₁ : ℂ, G z₁ (Complex.I * (t₂ : ℂ)) =
            ∑ p : idx × idx × idx, c₁ p *
              Complex.exp (((αC p.1 + βM p.2.1 : ℝ) : ℂ) * z₁) := by
          intro z₁; rw [hG_exp]; refine Finset.sum_congr rfl fun p _ => by dsimp only [c₁]; ring
        rw [hEq (u : ℂ)]
        refine hadamard_exp_sum_le_one c₁ (fun p => αC p.1 + βM p.2.1) ?_ ?_ hu
        · intro t₁; rw [← hEq]; exact hCorner00 t₁ t₂
        · intro t₁; rw [← hEq]; exact hCorner10 t₁ t₂
      have hGu1 : ∀ t₂ : ℝ, ‖G (u : ℂ) (1 + Complex.I * (t₂ : ℂ))‖ ≤ 1 := by
        intro t₂
        let c₁ : idx × idx × idx → ℂ := fun p =>
          coef p * Complex.exp (((βM p.2.1 + γD p.2.2 : ℝ) : ℂ) * (1 + Complex.I * (t₂ : ℂ)))
        have hEq : ∀ z₁ : ℂ, G z₁ (1 + Complex.I * (t₂ : ℂ)) =
            ∑ p : idx × idx × idx, c₁ p *
              Complex.exp (((αC p.1 + βM p.2.1 : ℝ) : ℂ) * z₁) := by
          intro z₁; rw [hG_exp]; refine Finset.sum_congr rfl fun p _ => by dsimp only [c₁]; ring
        rw [hEq (u : ℂ)]
        refine hadamard_exp_sum_le_one c₁ (fun p => αC p.1 + βM p.2.1) ?_ ?_ hu
        · intro t₁; rw [← hEq]; exact hCorner01 t₁ t₂
        · intro t₁; rw [← hEq]; exact hCorner11 t₁ t₂
      -- Step B: Apply 1D Hadamard in `z₂` at `z₁ = u`:
      have hGuv : ‖G (u : ℂ) (v : ℂ)‖ ≤ 1 := by
        let c₂ : idx × idx × idx → ℂ := fun p =>
          coef p * Complex.exp (((αC p.1 + βM p.2.1 : ℝ) : ℂ) * (u : ℂ))
        have hEq : ∀ z₂ : ℂ, G (u : ℂ) z₂ =
            ∑ p : idx × idx × idx, c₂ p *
              Complex.exp (((βM p.2.1 + γD p.2.2 : ℝ) : ℂ) * z₂) := by
          intro z₂; rw [hG_exp]
        rw [hEq (v : ℂ)]
        refine hadamard_exp_sum_le_one c₂ (fun p => βM p.2.1 + γD p.2.2) ?_ ?_ hv
        · intro t₂; rw [← hEq]; exact hGu0 t₂
        · intro t₂; rw [← hEq]; exact hGu1 t₂
      -- Step C: Evaluate `G (u : ℂ) (v : ℂ)` explicitly!
      have hBM_uv : BM ((u : ℂ) + (v : ℂ)) = (((S₀⁻¹ : ℝ) : ℂ)) • M_uv := by
        dsimp only [BM]
        rw [hM_svd, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          by_cases hτ0 : τ i = 0
          · have hσ0 : singularValues M_uv i = 0 := by
              rw [hτ_def i] at hτ0
              exact (div_eq_zero_iff.mp hτ0).resolve_right hS₀_pos.ne'
            simp [hτ0, hσ0]
          · have hτ_pos : 0 < τ i := lt_of_le_of_ne (hτ_nn i) (Ne.symm hτ0)
            simp only [hτ0, ↓reduceIte]
            have hcancel : ((Real.log (τ i) / (u + v) : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ)) =
                (Real.log (τ i) : ℂ) := by
              have huv_ne : (u : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast huv_pos.ne'
              push_cast
              exact div_mul_cancel₀ _ huv_ne
            rw [hcancel, ← Complex.ofReal_exp, Real.exp_log hτ_pos, hτ_def i]
            push_cast
            ring
        · simp [hij]
      have hAC_u_mul : AC (u : ℂ) * psdRpow C hC (u / 2) =
          (((α ^ (-(u / 2)) : ℝ) : ℂ)) • (W * SP) := by
        have h1 : UC * diagonal (fun i =>
              Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (u : ℂ))) * UCᴴ *
            psdRpow C hC (u / 2) =
            (((α ^ (-(u / 2)) : ℝ) : ℂ)) • supportProj C hC := by
          unfold psdRpow supportProj Matrix.IsHermitian.cfc
          simp only [Unitary.conjStarAlgAut_apply]
          have hst : star (hC.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
              (hC.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
          rw [hst, ← hUC_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
          let D₁ : Matrix idx idx ℂ := diagonal (fun i =>
            Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (u : ℂ)))
          let D₂ : Matrix idx idx ℂ := diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ (u / 2) else 0) ∘
            hC.isHermitian.eigenvalues)
          have hmulU : (UC * D₁ * UCᴴ) * (UC * D₂ * UCᴴ) = UC * (D₁ * D₂) * UCᴴ := by
            calc (UC * D₁ * UCᴴ) * (UC * D₂ * UCᴴ)
                = UC * D₁ * (UCᴴ * UC) * D₂ * UCᴴ := by simp only [Matrix.mul_assoc]
              _ = UC * (D₁ * D₂) * UCᴴ := by rw [hUC_U', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          change (UC * D₁ * UCᴴ) * (UC * D₂ * UCᴴ) = _
          rw [hmulU]
          congr 2
          dsimp only [D₁, D₂]
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
              Function.comp_apply]
            by_cases hpos : 0 < hC.isHermitian.eigenvalues i
            · simp only [hpos, ↓reduceIte, RCLike.ofReal_eq_complex_ofReal,
                Complex.ofReal_one, mul_one]
              have hevC_eq : evC i = α * hC.isHermitian.eigenvalues i := by
                rw [hevC_def i]; simp [hpos]
              have hprod : (-(Real.log (evC i) / 2 : ℝ) : ℂ) * (u : ℂ) =
                  ((Real.log (evC i) * (-(u / 2)) : ℝ) : ℂ) := by push_cast; ring
              rw [hprod, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (hevC_pos i)]
              norm_cast
              rw [hevC_eq, Real.mul_rpow (le_of_lt hα) (le_of_lt hpos), mul_assoc,
                ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
            · simp [hpos]
          · simp [hij]
        calc AC (u : ℂ) * psdRpow C hC (u / 2)
            = (W * SP) * (UC * diagonal (fun i =>
                Complex.exp ((-(Real.log (evC i) / 2 : ℝ) : ℂ) * (u : ℂ))) * UCᴴ *
                psdRpow C hC (u / 2)) := by dsimp only [AC]; simp only [Matrix.mul_assoc]
          _ = (W * SP) * ((((α ^ (-(u / 2)) : ℝ) : ℂ)) • supportProj C hC) := by rw [h1]
          _ = (((α ^ (-(u / 2)) : ℝ) : ℂ)) • (W * (SP * supportProj C hC)) := by
              simp only [Matrix.mul_smul, Matrix.mul_assoc]
          _ = (((α ^ (-(u / 2)) : ℝ) : ℂ)) • (W * SP) := by rw [hSP_supp]
      have hCD_v_mul : psdRpow D hD (v / 2) * CD (v : ℂ) =
          (((β ^ (-(v / 2)) : ℝ) : ℂ)) • SQ := by
        have h1 : psdRpow D hD (v / 2) *
            (UD * diagonal (fun k =>
              Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (v : ℂ))) * UDᴴ) =
            (((β ^ (-(v / 2)) : ℝ) : ℂ)) • supportProj D hD := by
          unfold psdRpow supportProj Matrix.IsHermitian.cfc
          simp only [Unitary.conjStarAlgAut_apply]
          have hst : star (hD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
              (hD.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
          rw [hst, ← hUD_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
          let D₁ : Matrix idx idx ℂ := diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ (v / 2) else 0) ∘
            hD.isHermitian.eigenvalues)
          let D₂ : Matrix idx idx ℂ := diagonal (fun k =>
            Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (v : ℂ)))
          have hmulU : (UD * D₁ * UDᴴ) * (UD * D₂ * UDᴴ) = UD * (D₁ * D₂) * UDᴴ := by
            calc (UD * D₁ * UDᴴ) * (UD * D₂ * UDᴴ)
                = UD * D₁ * (UDᴴ * UD) * D₂ * UDᴴ := by simp only [Matrix.mul_assoc]
              _ = UD * (D₁ * D₂) * UDᴴ := by rw [hUD_U', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          change (UD * D₁ * UDᴴ) * (UD * D₂ * UDᴴ) = _
          rw [hmulU]
          congr 2
          dsimp only [D₁, D₂]
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
              Function.comp_apply]
            by_cases hpos : 0 < hD.isHermitian.eigenvalues i
            · simp only [hpos, ↓reduceIte, RCLike.ofReal_eq_complex_ofReal,
                Complex.ofReal_one, mul_one]
              have hevD_eq : evD i = β * hD.isHermitian.eigenvalues i := by
                rw [hevD_def i]; simp [hpos]
              have hprod : (-(Real.log (evD i) / 2 : ℝ) : ℂ) * (v : ℂ) =
                  ((Real.log (evD i) * (-(v / 2)) : ℝ) : ℂ) := by push_cast; ring
              rw [hprod, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (hevD_pos i)]
              norm_cast
              rw [hevD_eq, Real.mul_rpow (le_of_lt hβ) (le_of_lt hpos), mul_comm (β ^ _),
                ← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
            · simp [hpos]
          · simp [hij]
        calc psdRpow D hD (v / 2) * CD (v : ℂ)
            = (psdRpow D hD (v / 2) *
                (UD * diagonal (fun k =>
                  Complex.exp ((-(Real.log (evD k) / 2 : ℝ) : ℂ) * (v : ℂ))) * UDᴴ)) * SQ := by
                dsimp only [CD]; simp only [Matrix.mul_assoc]
          _ = ((((β ^ (-(v / 2)) : ℝ) : ℂ)) • supportProj D hD) * SQ := by rw [h1]
          _ = (((β ^ (-(v / 2)) : ℝ) : ℂ)) • (supportProj D hD * SQ) := by rw [Matrix.smul_mul]
          _ = (((β ^ (-(v / 2)) : ℝ) : ℂ)) • SQ := by rw [hSQ_supp]
      have hG_eval : G (u : ℂ) (v : ℂ) =
          (((S₀⁻¹ * α ^ (-(u / 2)) * β ^ (-(v / 2)) : ℝ) : ℂ)) * (W * SP * SQ).trace := by
        dsimp only [G]
        rw [hBM_uv]
        dsimp only [M_uv]
        have hmat : AC (u : ℂ) * ((((S₀⁻¹ : ℝ) : ℂ)) •
            (psdRpow C hC (u / 2) * psdRpow D hD (v / 2))) * CD (v : ℂ) =
            (((S₀⁻¹ : ℝ) : ℂ)) • ((AC (u : ℂ) * psdRpow C hC (u / 2)) *
              (psdRpow D hD (v / 2) * CD (v : ℂ))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rw [hmat, hAC_u_mul, hCD_v_mul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
        push_cast
        ring
      have hscale_pos : 0 < S₀⁻¹ * α ^ (-(u / 2)) * β ^ (-(v / 2)) :=
        mul_pos (mul_pos (inv_pos.mpr hS₀_pos) (Real.rpow_pos_of_pos hα _))
          (Real.rpow_pos_of_pos hβ _)
      rw [hG_eval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hscale_pos),
        ← hF_eq_tr] at hGuv
      have hF_le : rootFidelity P Q ≤ S₀ * α ^ (u / 2) * β ^ (v / 2) := by
        have h1 : S₀ * α ^ (u / 2) * β ^ (v / 2) *
            (S₀⁻¹ * α ^ (-(u / 2)) * β ^ (-(v / 2))) = 1 := by
          have hα_c : α ^ (u / 2) * α ^ (-(u / 2)) = 1 := by
            rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]
          have hβ_c : β ^ (v / 2) * β ^ (-(v / 2)) = 1 := by
            rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
          calc S₀ * α ^ (u / 2) * β ^ (v / 2) * (S₀⁻¹ * α ^ (-(u / 2)) * β ^ (-(v / 2)))
              = (S₀ * S₀⁻¹) * (α ^ (u / 2) * α ^ (-(u / 2))) *
                  (β ^ (v / 2) * β ^ (-(v / 2))) := by ring
            _ = 1 * 1 * 1 := by rw [mul_inv_cancel₀ hS₀_pos.ne', hα_c, hβ_c]
            _ = 1 := by norm_num
        have hmult := mul_le_mul_of_nonneg_left hGuv
          (le_of_lt (mul_pos (mul_pos hS₀_pos (Real.rpow_pos_of_pos hα (u / 2)))
            (Real.rpow_pos_of_pos hβ (v / 2))))
        have hLHS : S₀ * α ^ (u / 2) * β ^ (v / 2) *
            (S₀⁻¹ * α ^ (-(u / 2)) * β ^ (-(v / 2)) * rootFidelity P Q) = rootFidelity P Q := by
          rw [← mul_assoc, h1, one_mul]
        rwa [hLHS, mul_one] at hmult
      have hsq_le : (rootFidelity P Q) ^ 2 ≤ (S₀ * α ^ (u / 2) * β ^ (v / 2)) ^ 2 :=
        pow_le_pow_left₀ (rootFidelity_nonneg P Q) hF_le 2
      have hRHS_eq : (S₀ * α ^ (u / 2) * β ^ (v / 2)) ^ 2 =
          α ^ u * β ^ v * Sr ^ (u + v) := by
        rw [mul_pow, mul_pow]
        have hS₀_sq : S₀ ^ 2 = Sr ^ (u + v) := by
          dsimp only [S₀, r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hSr_nn]
          congr 1
          push_cast
          field_simp [huv_pos.ne']
        have hα_sq : (α ^ (u / 2)) ^ 2 = α ^ u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hα)]; push_cast; ring_nf
        have hβ_sq : (β ^ (v / 2)) ^ 2 = β ^ v := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ)]; push_cast; ring_nf
        rw [hS₀_sq, hα_sq, hβ_sq]
        ring
      rwa [hRHS_eq] at hsq_le

/-! ## 5. Positivity of Spectral Sums and `U_Y(x, y) ≤ U_{Y, m}(x, y)` -/

lemma experimentSpectralFn_pos_arg {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Y : BinaryExperiment idx} (hY : Y.NonOrthogonal)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (if u + v ≤ 0 then
      0 < opNormSq (supportProj Y.state0 Y.h0.1 * supportProj Y.state1 Y.h1.1)
    else
      0 < schattenSum
        (psdRpow Y.state0 Y.h0.1 (u / 2) * psdRpow Y.state1 Y.h1.1 (v / 2))
        (2 / (u + v))) := by
  -- Apply `rootFidelity_sq_le_four_corner_spectral` to `P = Y.state0, Q = Y.state1` with `α = β = 1`!
  have htr_pos := (nonOrthogonal_trace_re_pos hY).1
  have hF_sq_pos : 0 < (rootFidelity Y.state0 Y.state1) ^ 2 :=
    lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul Y.h0.1 Y.h1.1)
  have hPtr : Y.state0.trace.re ≤ 1 := by rw [Y.h0.2]; simp
  have hQtr : Y.state1.trace.re ≤ 1 := by rw [Y.h1.2]; simp
  have hub := rootFidelity_sq_le_four_corner_spectral Y.h0.1 Y.h1.1 Y.h0.1 Y.h1.1
    zero_lt_one zero_lt_one
    (by simp [loewnerLE_refl]) (by simp [loewnerLE_refl]) hPtr hQtr hu hv
  split_ifs at hub ⊢ with huv0
  · linarith
  · have huv_pos : 0 < u + v := not_le.mp huv0
    simp only [Real.one_rpow, one_mul] at hub
    let Sr := schattenSum (psdRpow Y.state0 Y.h0.1 (u / 2) * psdRpow Y.state1 Y.h1.1 (v / 2))
      (2 / (u + v))
    have hSr_nn : 0 ≤ Sr := Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (singularValues_nonneg _ i) _
    by_contra hle
    have h0 : Sr = 0 := le_antisymm (not_lt.mp hle) hSr_nn
    change (rootFidelity Y.state0 Y.state1) ^ 2 ≤ Sr ^ (u + v) at hub
    rw [h0, Real.zero_rpow huv_pos.ne'] at hub
    linarith

/-- Upper bound `g_Y(w) ≤ M_Y` on `[0, 1]^2` for any non-orthogonal binary quantum experiment `Y`. -/
lemma experimentSpectralFn_bddAbove {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Y : BinaryExperiment idx} (hY : Y.NonOrthogonal) :
    ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 →
      experimentSpectralFn Y w ≤ M := by
  have htr_pos := (nonOrthogonal_trace_re_pos hY).1
  have hF_sq_pos : 0 < (rootFidelity Y.state0 Y.state1) ^ 2 :=
    lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul Y.h0.1 Y.h1.1)
  refine ⟨-Real.log ((rootFidelity Y.state0 Y.state1) ^ 2), fun w hw1 hw2 => ?_⟩
  have hPtr : Y.state0.trace.re ≤ 1 := by rw [Y.h0.2]; simp
  have hQtr : Y.state1.trace.re ≤ 1 := by rw [Y.h1.2]; simp
  have hub := rootFidelity_sq_le_four_corner_spectral Y.h0.1 Y.h1.1 Y.h0.1 Y.h1.1
    zero_lt_one zero_lt_one
    (by simp [loewnerLE_refl]) (by simp [loewnerLE_refl]) hPtr hQtr hw1 hw2
  have hpos := experimentSpectralFn_pos_arg hY hw1 hw2
  unfold experimentSpectralFn
  split_ifs at hub hpos ⊢ with huv0
  · exact neg_le_neg (Real.log_le_log hF_sq_pos hub)
  · have huv_pos : 0 < w.1 + w.2 := not_le.mp huv0
    simp only [Real.one_rpow, one_mul] at hub
    have hlog := Real.log_le_log hF_sq_pos hub
    rw [Real.log_rpow hpos] at hlog
    linarith

/-- **Exact Joint-Exponent Spectral Lower Bound (`U_Y(x, y) ≤ U_{Y, m}(x, y)`)**:
for any non-orthogonal binary quantum experiment `Y`, any `m ≥ 1`, and any `x, y : ℝ`,
`experimentEnvelope Y x y ≤ finiteJointExponent Y m x y`. -/
theorem finiteJointExponent_ge_experimentEnvelope {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Y : BinaryExperiment idx} (hY : Y.NonOrthogonal)
    {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    experimentEnvelope Y x y ≤ finiteJointExponent Y m x y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  have : Nonempty idx := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    apply hY
    simp [Matrix.trace]
  -- Note `jointExponentFidelitySq Y_m (exp(m*x)) (exp(m*y)) > 0`?
  -- Wait: for general `x, y ≥ 0` (or even `x, y : ℝ` by scaling `P = min(1, e^{mx}) C_m`!),
  -- let `s = min 1 (exp(m*x)) > 0` and `t = min 1 (exp(m*y)) > 0`!
  let s : ℝ := min 1 (Real.exp (m * x))
  let t : ℝ := min 1 (Real.exp (m * y))
  have hs_pos : 0 < s := lt_min zero_lt_one (Real.exp_pos _)
  have ht_pos : 0 < t := lt_min zero_lt_one (Real.exp_pos _)
  let Cm := tensorPowerMat Y.state0 m
  let Dm := tensorPowerMat Y.state1 m
  have hCm_st : IsQuantumState Cm := tensorPowerMat_isQuantumState Y.h0 m
  have hDm_st : IsQuantumState Dm := tensorPowerMat_isQuantumState Y.h1 m
  have h_feas_pos : 0 < jointExponentFidelitySq Cm Dm (Real.exp (m * x)) (Real.exp (m * y)) := by
    let P₀ := (s : ℂ) • Cm
    let Q₀ := (t : ℂ) • Dm
    have hP₀_psd : P₀.PosSemidef := hCm_st.1.smul (by exact_mod_cast le_of_lt hs_pos)
    have hQ₀_psd : Q₀.PosSemidef := hDm_st.1.smul (by exact_mod_cast le_of_lt ht_pos)
    have hP₀_le : LoewnerLE P₀ ((Real.exp (m * x) : ℂ) • Cm) := by
      rw [LoewnerLE, ← sub_smul]
      have : (0 : ℝ) ≤ Real.exp (m * x) - s := sub_nonneg.mpr (min_le_right _ _)
      exact hCm_st.1.smul (by exact_mod_cast this)
    have hQ₀_le : LoewnerLE Q₀ ((Real.exp (m * y) : ℂ) • Dm) := by
      rw [LoewnerLE, ← sub_smul]
      have : (0 : ℝ) ≤ Real.exp (m * y) - t := sub_nonneg.mpr (min_le_right _ _)
      exact hDm_st.1.smul (by exact_mod_cast this)
    have hP₀_tr : P₀.trace.re ≤ 1 := by
      dsimp only [P₀]; rw [Matrix.trace_smul, hCm_st.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact min_le_left _ _
    have hQ₀_tr : Q₀.trace.re ≤ 1 := by
      dsimp only [Q₀]; rw [Matrix.trace_smul, hDm_st.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact min_le_left _ _
    have htr_pos : 0 < (P₀ * Q₀).trace.re := by
      dsimp only [P₀, Q₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        tensorPowerMat_mul, tensorPowerMat_trace]
      have ⟨hre, him⟩ := nonOrthogonal_trace_re_pos hY
      have hCeq : (Y.state0 * Y.state1).trace = (((Y.state0 * Y.state1).trace.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hCeq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (mul_pos hs_pos ht_pos) (pow_pos hre m)
    have hF_pos : 0 < (rootFidelity P₀ Q₀) ^ 2 :=
      lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul hP₀_psd hQ₀_psd)
    exact lt_of_lt_of_le hF_pos (le_csSup (jointExponentFidelitySq_bddAbove _ _ _ _)
      ⟨P₀, Q₀, hP₀_psd, hP₀_le, hP₀_tr, hQ₀_psd, hQ₀_le, hQ₀_tr, rfl⟩)
  rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hY)]
  intro w hw1 hw2
  -- Show `jointExponentFidelitySq Cm Dm (exp(m*x)) (exp(m*y)) ≤ exp(m * (w.1*x + w.2*y - g_Y(w)))`!
  have hF_ub : jointExponentFidelitySq Cm Dm (Real.exp (m * x)) (Real.exp (m * y)) ≤
      Real.exp (m * (w.1 * x + w.2 * y - experimentSpectralFn Y w)) := by
    have hne : { v : ℝ | ∃ P Q : Matrix (Fin m → idx) (Fin m → idx) ℂ,
        P.PosSemidef ∧ LoewnerLE P ((Real.exp (m * x) : ℂ) • Cm) ∧ P.trace.re ≤ 1 ∧
        Q.PosSemidef ∧ LoewnerLE Q ((Real.exp (m * y) : ℂ) • Dm) ∧ Q.trace.re ≤ 1 ∧
        v = (rootFidelity P Q) ^ 2 }.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      unfold jointExponentFidelitySq at h_feas_pos
      rw [hem, Real.sSup_empty] at h_feas_pos
      linarith
    rw [jointExponentFidelitySq, csSup_le_iff (jointExponentFidelitySq_bddAbove _ _ _ _) hne]
    rintro v ⟨P, Q, hP, hPC, hPtr, hQ, hQD, hQtr, rfl⟩
    have h4 := rootFidelity_sq_le_four_corner_spectral hCm_st.1 hDm_st.1 hP hQ
      (Real.exp_pos (m * x)) (Real.exp_pos (m * y)) hPC hQD hPtr hQtr hw1 hw2
    have hpos := experimentSpectralFn_pos_arg hY hw1 hw2
    unfold experimentSpectralFn
    split_ifs at h4 hpos ⊢ with huv0
    · have hw0 : w.1 = 0 ∧ w.2 = 0 := ⟨by linarith [hw1.1, hw2.1], by linarith [hw1.1, hw2.1]⟩
      rw [supportProj_tensorPowerMat Y.state0 Y.h0.1 m,
        supportProj_tensorPowerMat Y.state1 Y.h1.1 m, tensorPowerMat_mul,
        opNormSq_tensorPowerMat] at h4
      have hpow_eq : (opNormSq (supportProj Y.state0 Y.h0.1 * supportProj Y.state1 Y.h1.1)) ^ m =
          Real.exp ((m : ℝ) *
            Real.log (opNormSq (supportProj Y.state0 Y.h0.1 * supportProj Y.state1 Y.h1.1))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
      rw [hpow_eq] at h4
      rw [hw0.1, hw0.2, zero_mul, zero_mul, add_zero, zero_sub, neg_neg]
      exact h4
    · have huv_pos : 0 < w.1 + w.2 := not_le.mp huv0
      have hr_pos : 0 < 2 / (w.1 + w.2) := div_pos two_pos huv_pos
      rw [psdRpow_tensorPowerMat Y.state0 Y.h0.1 m (w.1 / 2),
        psdRpow_tensorPowerMat Y.state1 Y.h1.1 m (w.2 / 2), tensorPowerMat_mul,
        schattenSum_tensorPowerMat _ m hr_pos] at h4
      have hexp1 : (Real.exp (m * x)) ^ w.1 = Real.exp (m * (w.1 * x)) := by
        rw [← Real.exp_mul]; ring_nf
      have hexp2 : (Real.exp (m * y)) ^ w.2 = Real.exp (m * (w.2 * y)) := by
        rw [← Real.exp_mul]; ring_nf
      have hexp3 : ((schattenSum
            (psdRpow Y.state0 Y.h0.1 (w.1 / 2) * psdRpow Y.state1 Y.h1.1 (w.2 / 2))
            (2 / (w.1 + w.2))) ^ m) ^ (w.1 + w.2) =
          Real.exp (m * ((w.1 + w.2) * Real.log (schattenSum
            (psdRpow Y.state0 Y.h0.1 (w.1 / 2) * psdRpow Y.state1 Y.h1.1 (w.2 / 2))
            (2 / (w.1 + w.2))))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos),
          Real.rpow_def_of_pos hpos]
        ring_nf
      rw [hexp1, hexp2, hexp3, ← Real.exp_add, ← Real.exp_add] at h4
      refine le_trans h4 (Real.exp_le_exp.mpr ?_)
      linarith
  have hlog := Real.log_le_log h_feas_pos hF_ub
  rw [Real.log_exp] at hlog
  unfold finiteJointExponent
  have h1 : Real.log (jointExponentFidelitySq Cm Dm (Real.exp (m * x)) (Real.exp (m * y))) / (m : ℝ) ≤
      w.1 * x + w.2 * y - experimentSpectralFn Y w := by
    rw [div_le_iff₀ hm_pos]; linarith
  have h2 : -(1 / (m : ℝ)) *
      Real.log (jointExponentFidelitySq Cm Dm (Real.exp (m * x)) (Real.exp (m * y))) =
      -(Real.log (jointExponentFidelitySq Cm Dm (Real.exp (m * x)) (Real.exp (m * y))) / (m : ℝ)) := by
    ring
  rw [h2]
  linarith

/-! ## 6. Positivity of `g_X(0, 0)` for Disjoint Supports and Values at `(1, 1)` -/

/-- If `X` has disjoint supports and is non-orthogonal, then `‖Π_A Π_B‖_op^2 < 1`, hence
`g_X(0, 0) > 0`. -/
theorem experimentSpectralFn_zero_pos {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hdisj : X.DisjointSupport) (hnon : X.NonOrthogonal) :
    0 < experimentSpectralFn X (0, 0) := by
  have hpos : 0 < opNormSq (supportProj X.state0 X.h0.1 * supportProj X.state1 X.h1.1) := by
    have h := experimentSpectralFn_pos_arg hnon (u := 0) (v := 0)
      ⟨le_refl 0, zero_le_one⟩ ⟨le_refl 0, zero_le_one⟩
    simpa using h
  have : Nonempty idx := by
    by_contra hem; rw [not_nonempty_iff] at hem; apply hnon; simp [Matrix.trace]
  obtain ⟨projA, hprojA_eq⟩ : ∃ projA : Matrix idx idx ℂ, projA = supportProj X.state0 X.h0.1 :=
    ⟨_, rfl⟩
  obtain ⟨projB, hprojB_eq⟩ : ∃ projB : Matrix idx idx ℂ, projB = supportProj X.state1 X.h1.1 :=
    ⟨_, rfl⟩
  have hprojA_herm : projA.IsHermitian := by
    rw [hprojA_eq]; exact supportProj_isHermitian X.state0 X.h0.1
  have hprojB_herm : projB.IsHermitian := by
    rw [hprojB_eq]; exact supportProj_isHermitian X.state1 X.h1.1
  have hprojA_idem : projA * projA = projA := by
    rw [hprojA_eq, ← psdRpow_zero_eq_supportProj, psdRpow_mul_psdRpow, add_zero]
  have hprojB_idem : projB * projB = projB := by
    rw [hprojB_eq, ← psdRpow_zero_eq_supportProj, psdRpow_mul_psdRpow, add_zero]
  have hprojA_le1 : LoewnerLE projA 1 := by
    rw [hprojA_eq]; unfold supportProj Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply]
    have hst : star (X.h0.1.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
        (X.h0.1.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
    rw [hst]
    let U : Matrix idx idx ℂ := X.h0.1.isHermitian.eigenvectorUnitary
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp X.h0.1.isHermitian.eigenvectorUnitary.2
    have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
    rw [LoewnerLE, hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsub : diagonal (fun _ : idx => (1 : ℂ)) -
        diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then 1 else 0) ∘
          X.h0.1.isHermitian.eigenvalues) =
        diagonal (fun i => if 0 < X.h0.1.isHermitian.eigenvalues i then (0 : ℂ) else 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; split_ifs <;> norm_num
    rw [hsub]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num
  have hprojB_le1 : LoewnerLE projB 1 := by
    rw [hprojB_eq]; unfold supportProj Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply]
    have hst : star (X.h1.1.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
        (X.h1.1.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
    rw [hst]
    let U : Matrix idx idx ℂ := X.h1.1.isHermitian.eigenvectorUnitary
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp X.h1.1.isHermitian.eigenvectorUnitary.2
    have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
    rw [LoewnerLE, hone, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsub : diagonal (fun _ : idx => (1 : ℂ)) -
        diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then 1 else 0) ∘
          X.h1.1.isHermitian.eigenvalues) =
        diagonal (fun i => if 0 < X.h1.1.isHermitian.eigenvalues i then (0 : ℂ) else 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; split_ifs <;> norm_num
    rw [hsub]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> norm_num
  -- Show `opNormSq (projA * projB) < 1`:
  let hPSD := Matrix.posSemidef_conjTranspose_mul_self (projA * projB)
  have hlt1 : opNormSq (projA * projB) < 1 := by
    unfold opNormSq
    rw [dif_pos Finset.univ_nonempty, Finset.sup'_lt_iff]
    intro i _
    let v := (hPSD.isHermitian.eigenvectorBasis i).ofLp
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h := orthonormal_iff_ite.mp hPSD.isHermitian.eigenvectorBasis.orthonormal i i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, if_pos rfl] at h
      exact h
    have hv_ne0 : v ≠ 0 := by
      intro hv0; simp [hv0] at hv_norm
    have heig : ((projA * projB)ᴴ * (projA * projB)) *ᵥ v =
        ((hPSD.isHermitian.eigenvalues i : ℝ) : ℂ) • v :=
      hPSD.isHermitian.mulVec_eigenvectorBasis i
    have hquad_eq : (star v ⬝ᵥ (((projA * projB)ᴴ * (projA * projB)) *ᵥ v)).re =
        hPSD.isHermitian.eigenvalues i := by
      rw [heig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
    have hle_one : hPSD.isHermitian.eigenvalues i ≤ 1 := by
      have hM_le1 : LoewnerLE ((projA * projB)ᴴ * (projA * projB)) 1 := by
        have : (projA * projB)ᴴ * (projA * projB) = projB * (projA * projA) * projBᴴ := by
          simp [Matrix.conjTranspose_mul, hprojA_herm.eq, hprojB_herm.eq, Matrix.mul_assoc]
        rw [this, hprojA_idem]
        refine loewnerLE_trans (loewnerLE_conjTranspose_mul_mul hprojA_le1 projB) ?_
        rw [Matrix.mul_one, hprojB_herm.eq, hprojB_idem]
        exact hprojB_le1
      have hq := hM_le1.re_dotProduct_nonneg v
      change 0 ≤ (star v ⬝ᵥ ((1 - (projA * projB)ᴴ * (projA * projB)) *ᵥ v)).re at hq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        hquad_eq, hv_norm, Complex.one_re] at hq
      linarith
    refine lt_of_le_of_ne hle_one fun heq1 => ?_
    have hprojBv_le : (star (projB *ᵥ v) ⬝ᵥ (projB *ᵥ v)).re ≤ 1 := by
      have h1 : star (projB *ᵥ v) ⬝ᵥ (projB *ᵥ v) = star v ⬝ᵥ (projB *ᵥ v) := by
        rw [Matrix.star_mulVec, hprojB_herm.eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hprojB_idem]
      have hq := hprojB_le1.re_dotProduct_nonneg v
      change 0 ≤ (star v ⬝ᵥ ((1 - projB) *ᵥ v)).re at hq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        hv_norm, Complex.one_re] at hq
      rw [h1]; linarith
    have hprojABv_eq1 : (star ((projA * projB) *ᵥ v) ⬝ᵥ ((projA * projB) *ᵥ v)).re = 1 := by
      have : star ((projA * projB) *ᵥ v) ⬝ᵥ ((projA * projB) *ᵥ v) =
          star v ⬝ᵥ (((projA * projB)ᴴ * (projA * projB)) *ᵥ v) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [this, hquad_eq, heq1]
    have hprojA_diff : (star ((1 - projA) *ᵥ (projB *ᵥ v)) ⬝ᵥ ((1 - projA) *ᵥ (projB *ᵥ v))).re = 0 := by
      have h_idemp1 : (1 - projA)ᴴ * (1 - projA) = 1 - projA := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hprojA_herm.eq,
          Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hprojA_idem]
        abel
      have h_eq : star ((1 - projA) *ᵥ (projB *ᵥ v)) ⬝ᵥ ((1 - projA) *ᵥ (projB *ᵥ v)) =
          star (projB *ᵥ v) ⬝ᵥ (projB *ᵥ v) -
            star ((projA * projB) *ᵥ v) ⬝ᵥ ((projA * projB) *ᵥ v) := by
        have hsub2 : star (projB *ᵥ v) ⬝ᵥ (projA *ᵥ (projB *ᵥ v)) =
            star ((projA * projB) *ᵥ v) ⬝ᵥ ((projA * projB) *ᵥ v) := by
          have hmat : projB * (projA * projB) = (projB * projA) * (projA * projB) := by
            calc projB * (projA * projB) = projB * ((projA * projA) * projB) := by rw [hprojA_idem]
              _ = (projB * projA) * (projA * projB) := by simp only [Matrix.mul_assoc]
          simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.conjTranspose_mul, hprojA_herm.eq, hprojB_herm.eq, hmat]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h_idemp1,
          Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hsub2]
      have hnn := (Matrix.PosSemidef.one (n := idx) (R := ℂ)).re_dotProduct_nonneg
        ((1 - projA) *ᵥ (projB *ᵥ v))
      simp only [Matrix.one_mulVec] at hnn
      have hub' : (star ((1 - projA) *ᵥ (projB *ᵥ v)) ⬝ᵥ ((1 - projA) *ᵥ (projB *ᵥ v))).re ≤ 0 := by
        rw [h_eq, Complex.sub_re, hprojABv_eq1]; linarith
      exact le_antisymm hub' hnn
    have hprojA_fix : projA *ᵥ (projB *ᵥ v) = projB *ᵥ v := by
      have him := herm_quad_im_zero Matrix.isHermitian_one ((1 - projA) *ᵥ (projB *ᵥ v))
      simp only [Matrix.one_mulVec] at him
      have h0c : star ((1 - projA) *ᵥ (projB *ᵥ v)) ⬝ᵥ ((1 - projA) *ᵥ (projB *ᵥ v)) = 0 := by
        apply Complex.ext
        · exact hprojA_diff
        · exact him
      have h0v := (star_dotProduct_self_eq_zero_iff _).mp h0c
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0v
      exact h0v.symm
    let u := projB *ᵥ v
    have hu_ne0 : u ≠ 0 := by
      intro hu0
      have : (projA * projB) *ᵥ v = 0 := by
        rw [← Matrix.mulVec_mulVec, show projB *ᵥ v = u from rfl, hu0, Matrix.mulVec_zero]
      simp [this] at hprojABv_eq1
    have h_range_eq : ∀ (M : Matrix idx idx ℂ) (hM : M.PosSemidef) (y : idx → ℂ),
        supportProj M hM *ᵥ y ∈ LinearMap.range M.mulVecLin := by
      intro M hM y
      let pinv1 := psdRpow M hM (-1)
      have hmul : M * pinv1 = supportProj M hM := by
        have hM1 : psdRpow M hM 1 = M := by
          have := supportProj_mul_self M hM
          unfold psdRpow Matrix.IsHermitian.cfc
          have hspec := hM.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec ⊢
          conv_rhs => rw [hspec]
          congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun j => ?_
          simp only [Function.comp_apply]
          by_cases hp : 0 < hM.isHermitian.eigenvalues j
          · simp [hp]
          · have h0 : hM.isHermitian.eigenvalues j = 0 :=
              le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg j)
            simp [h0]
        calc M * pinv1 = psdRpow M hM 1 * psdRpow M hM (-1) := by rw [hM1]
          _ = psdRpow M hM (1 + -1) := psdRpow_mul_psdRpow M hM 1 (-1)
          _ = supportProj M hM := by rw [add_neg_cancel, psdRpow_zero_eq_supportProj]
      refine ⟨pinv1 *ᵥ y, ?_⟩
      change M *ᵥ (pinv1 *ᵥ y) = supportProj M hM *ᵥ y
      rw [Matrix.mulVec_mulVec, hmul]
    have hu_in_A : u ∈ LinearMap.range X.state0.mulVecLin := by
      change projB *ᵥ v ∈ LinearMap.range X.state0.mulVecLin
      rw [← hprojA_fix, hprojA_eq]
      exact h_range_eq X.state0 X.h0.1 u
    have hu_in_B : u ∈ LinearMap.range X.state1.mulVecLin := by
      dsimp only [u]; rw [hprojB_eq]
      exact h_range_eq X.state1 X.h1.1 v
    have hu_bot : u ∈ (⊥ : Submodule ℂ (idx → ℂ)) := by
      rw [← hdisj]
      exact ⟨hu_in_A, hu_in_B⟩
    exact hu_ne0 ((Submodule.mem_bot ℂ).mp hu_bot)
  unfold experimentSpectralFn
  simp only [add_zero, le_refl, ↓reduceIte]
  rw [← hprojA_eq, ← hprojB_eq] at hpos ⊢
  exact neg_pos.mpr (Real.log_neg hpos hlt1)

lemma trace_re_cfc_sqrt {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) :
    (CFC.sqrt M).trace.re = ∑ i : idx, Real.sqrt (hM.isHermitian.eigenvalues i) := by
  have hUU : (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
      (hM.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  rw [cfc_sqrt_eq_spectral hM, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Function.comp_apply,
    Complex.re_sum, Complex.ofReal_re]

/-- Evaluation of `experimentSpectralFn` at `(1, 1)`: `g_X(1, 1) = -log(F(A, B)^2)`. -/
theorem experimentSpectralFn_one_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hnon : X.NonOrthogonal) :
    experimentSpectralFn X (1, 1) = -Real.log ((rootFidelity X.state0 X.state1) ^ 2) := by
  have htr_pos := (nonOrthogonal_trace_re_pos hnon).1
  have hF_sq_pos : 0 < (rootFidelity X.state0 X.state1) ^ 2 :=
    lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul X.h0.1 X.h1.1)
  have _ := hF_sq_pos
  unfold experimentSpectralFn
  have hnot : ¬ ((1 : ℝ) + 1 ≤ 0) := by norm_num
  simp only [hnot, ↓reduceIte]
  have h22 : (2 : ℝ) / (1 + 1) = 1 := by norm_num
  rw [h22, psdRpow_half_eq_sqrt, psdRpow_half_eq_sqrt]
  let SA := CFC.sqrt X.state0
  let SB := CFC.sqrt X.state1
  have hSA_herm : SA.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hSB_herm : SB.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hSAA : SA * SA = X.state0 := CFC.sqrt_mul_sqrt_self X.state0 X.h0.1.nonneg
  have hMM : (SA * SB)ᴴ * (SA * SB) = SB * X.state0 * SB := by
    rw [Matrix.conjTranspose_mul, hSA_herm.eq, hSB_herm.eq]
    calc (SB * SA) * (SA * SB) = SB * (SA * SA) * SB := by simp [Matrix.mul_assoc]
      _ = SB * X.state0 * SB := by rw [hSAA]
  have hSch : schattenSum (SA * SB) 1 = rootFidelity X.state1 X.state0 := by
    have hM_psd : (SB * X.state0 * SB).PosSemidef := by
      have : SB * X.state0 * SB = SB * X.state0 * SBᴴ := by rw [hSB_herm.eq]
      rw [this]; exact X.h0.1.mul_mul_conjTranspose_same SB
    unfold schattenSum singularValues rootFidelity
    rw [trace_re_cfc_sqrt hM_psd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_one]
    have hEq_ev : (Matrix.posSemidef_conjTranspose_mul_self (SA * SB)).isHermitian.eigenvalues =
        hM_psd.isHermitian.eigenvalues := by
      rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, hMM]
    rw [hEq_ev]
  rw [hSch, rootFidelity_comm X.h1.1 X.h0.1, Real.log_pow]
  push_cast
  ring

/-! ## 7. Weyl Eigenvalue Monotonicity, Coordinate Lipschitz Bounds, and `U_Y(0, 0) = g_Y(1, 1)` -/

/-- Value of `experimentEnvelope Y` at the origin `(0, 0)`: `U_Y(0, 0) = g_Y(1, 1)`. -/
theorem experimentEnvelope_zero_zero {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Y : BinaryExperiment idx} (hY : Y.NonOrthogonal) :
    experimentEnvelope Y 0 0 = experimentSpectralFn Y (1, 1) := by
  apply le_antisymm
  · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hY)]
    intro w hw1 hw2
    simp only [mul_zero, sub_zero]
    rw [experimentSpectralFn_one_one hY]
    have htr_pos := (nonOrthogonal_trace_re_pos hY).1
    have hF_sq_pos : 0 < (rootFidelity Y.state0 Y.state1) ^ 2 :=
      lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul Y.h0.1 Y.h1.1)
    have hPtr : Y.state0.trace.re ≤ 1 := by rw [Y.h0.2]; simp
    have hQtr : Y.state1.trace.re ≤ 1 := by rw [Y.h1.2]; simp
    have hub := rootFidelity_sq_le_four_corner_spectral Y.h0.1 Y.h1.1 Y.h0.1 Y.h1.1
      zero_lt_one zero_lt_one
      (by simp [loewnerLE_refl]) (by simp [loewnerLE_refl]) hPtr hQtr hw1 hw2
    have hpos := experimentSpectralFn_pos_arg hY hw1 hw2
    unfold experimentSpectralFn
    split_ifs at hub hpos ⊢ with huv0
    · exact neg_le_neg (Real.log_le_log hF_sq_pos hub)
    · simp only [Real.one_rpow, one_mul] at hub
      have hlog := Real.log_le_log hF_sq_pos hub
      rw [Real.log_rpow hpos] at hlog
      linarith
  · have hle := le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hY)
      (w := (1, 1)) ⟨zero_le_one, le_refl 1⟩ ⟨zero_le_one, le_refl 1⟩ 0 0
    simpa [experimentEnvelope] using hle

/-- **Weyl Eigenvalue Monotonicity**: if `A ≤ B` in the Loewner order (`LoewnerLE A B`) for
Hermitian matrices `A, B`, then `λ_k(A) ≤ λ_k(B)` for every sorted index `k`. -/
theorem hermitian_eigenvalues₀_mono {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : LoewnerLE A B) (k : Fin (Fintype.card idx)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  let e : Fin (Fintype.card idx) ≃ idx := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hevA : ∀ j : Fin (Fintype.card idx), hA.eigenvalues (e j) = hA.eigenvalues₀ j := by
    intro j; unfold Matrix.IsHermitian.eigenvalues; simp [e]
  have hevB : ∀ j : Fin (Fintype.card idx), hB.eigenvalues (e j) = hB.eigenvalues₀ j := by
    intro j; unfold Matrix.IsHermitian.eigenvalues; simp [e]
  let I_A := { j : Fin (Fintype.card idx) // j ≤ k }
  let I_B := { j : Fin (Fintype.card idx) // k ≤ j }
  let v_A : I_A → (idx → ℂ) := fun j => (hA.eigenvectorBasis (e j.1)).ofLp
  let v_B : I_B → (idx → ℂ) := fun j => (hB.eigenvectorBasis (e j.1)).ofLp
  have hvA_orth : ∀ j₁ j₂ : I_A, star (v_A j₁) ⬝ᵥ v_A j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (e j₁.1) (e j₂.1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    have hinj : (e j₁.1 = e j₂.1) ↔ (j₁ = j₂) := by rw [e.apply_eq_iff_eq, Subtype.ext_iff]
    simpa [v_A, hinj] using h
  have hvB_orth : ∀ j₁ j₂ : I_B, star (v_B j₁) ⬝ᵥ v_B j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal (e j₁.1) (e j₂.1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    have hinj : (e j₁.1 = e j₂.1) ↔ (j₁ = j₂) := by rw [e.apply_eq_iff_eq, Subtype.ext_iff]
    simpa [v_B, hinj] using h
  let f_A : (I_A → ℂ) →ₗ[ℂ] (idx → ℂ) :=
    { toFun := fun c => ∑ j : I_A, c j • v_A j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  let f_B : (I_B → ℂ) →ₗ[ℂ] (idx → ℂ) :=
    { toFun := fun c => ∑ j : I_B, c j • v_B j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have hfA_proj : ∀ (c : I_A → ℂ) (j₀ : I_A), star (v_A j₀) ⬝ᵥ f_A c = c j₀ := by
    intro c j₀
    change star (v_A j₀) ⬝ᵥ (∑ j : I_A, c j • v_A j) = c j₀
    rw [dotProduct_sum]
    simp only [dotProduct_smul, hvA_orth, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfB_proj : ∀ (c : I_B → ℂ) (j₀ : I_B), star (v_B j₀) ⬝ᵥ f_B c = c j₀ := by
    intro c j₀
    change star (v_B j₀) ⬝ᵥ (∑ j : I_B, c j • v_B j) = c j₀
    rw [dotProduct_sum]
    simp only [dotProduct_smul, hvB_orth, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfA_inj : Function.Injective f_A := by
    intro c₁ c₂ hEq
    funext j₀
    rw [← hfA_proj c₁ j₀, ← hfA_proj c₂ j₀, hEq]
  have hfB_inj : Function.Injective f_B := by
    intro c₁ c₂ hEq
    funext j₀
    rw [← hfB_proj c₁ j₀, ← hfB_proj c₂ j₀, hEq]
  have hrank_A : Module.finrank ℂ ↥(LinearMap.range f_A) = Fintype.card I_A := by
    rw [LinearMap.finrank_range_of_inj hfA_inj, Module.finrank_fintype_fun_eq_card]
  have hrank_B : Module.finrank ℂ ↥(LinearMap.range f_B) = Fintype.card I_B := by
    rw [LinearMap.finrank_range_of_inj hfB_inj, Module.finrank_fintype_fun_eq_card]
  have hcard_sum : Fintype.card I_A + Fintype.card I_B = Fintype.card idx + 1 := by
    let s₁ := Finset.univ.filter (fun j : Fin (Fintype.card idx) => j ≤ k)
    let s₂ := Finset.univ.filter (fun j : Fin (Fintype.card idx) => k ≤ j)
    have hc1 : Fintype.card I_A = s₁.card := Fintype.card_of_subtype s₁ (fun _ => Finset.mem_filter_univ _)
    have hc2 : Fintype.card I_B = s₂.card := Fintype.card_of_subtype s₂ (fun _ => Finset.mem_filter_univ _)
    rw [hc1, hc2, ← Finset.card_union_add_card_inter]
    have hunion : s₁ ∪ s₂ = Finset.univ := by
      ext j; simp [s₁, s₂, le_total]
    have hinter : s₁ ∩ s₂ = {k} := by
      ext j
      simp only [s₁, s₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, ← le_antisymm_iff]
    rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  have hinf_pos : 1 ≤ Module.finrank ℂ ↥(LinearMap.range f_A ⊓ LinearMap.range f_B) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f_A) (LinearMap.range f_B)
    have hsup_le : Module.finrank ℂ ↥(LinearMap.range f_A ⊔ LinearMap.range f_B) ≤ Fintype.card idx := by
      have h1 := Submodule.finrank_le (LinearMap.range f_A ⊔ LinearMap.range f_B)
      rwa [Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hinf_ne : LinearMap.range f_A ⊓ LinearMap.range f_B ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  rcases hx_mem with ⟨⟨cA, rfl⟩, ⟨cB, hxB⟩⟩
  have hnorm_A : (star (f_A cA) ⬝ᵥ f_A cA).re = ∑ j : I_A, ‖cA j‖ ^ 2 := by
    have h1 : star (f_A cA) ⬝ᵥ f_A cA = ∑ j : I_A, star (cA j) * (star (v_A j) ⬝ᵥ f_A cA) := by
      change star (∑ j : I_A, cA j • v_A j) ⬝ᵥ f_A cA = _
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_dotProduct, smul_eq_mul]
    rw [h1]
    simp_rw [hfA_proj, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : star (cA j) * cA j = ((‖cA j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hnorm_pos : 0 < (star (f_A cA) ⬝ᵥ f_A cA).re := by
    have him0 : (star (f_A cA) ⬝ᵥ f_A cA).im = 0 := by
      have h := herm_quad_im_zero Matrix.isHermitian_one (f_A cA)
      simpa using h
    have hnn : 0 ≤ (star (f_A cA) ⬝ᵥ f_A cA).re := by
      rw [hnorm_A]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hx_ne ?_
    refine (star_dotProduct_self_eq_zero_iff _).mp ?_
    apply Complex.ext <;> simp [← h0, him0]
  have hquad_A : hA.eigenvalues₀ k * (star (f_A cA) ⬝ᵥ f_A cA).re ≤
      (star (f_A cA) ⬝ᵥ (A *ᵥ f_A cA)).re := by
    have hAv : A *ᵥ f_A cA = f_A (fun j => cA j * ((hA.eigenvalues₀ j.1 : ℝ) : ℂ)) := by
      change A *ᵥ (∑ j : I_A, cA j • v_A j) = ∑ j : I_A, (cA j * ((hA.eigenvalues₀ j.1 : ℝ) : ℂ)) • v_A j
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
      have heig := hA.mulVec_eigenvectorBasis (e j.1)
      rw [hevA j.1] at heig
      change cA j • (A *ᵥ (hA.eigenvectorBasis (e j.1)).ofLp) = _
      rw [heig]
      ext i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, v_A]
      ring
    have h1 : star (f_A cA) ⬝ᵥ (A *ᵥ f_A cA) =
        ∑ j : I_A, star (cA j) * (cA j * ((hA.eigenvalues₀ j.1 : ℝ) : ℂ)) := by
      rw [hAv]
      change star (∑ j : I_A, cA j • v_A j) ⬝ᵥ _ = _
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_dotProduct, hfA_proj, smul_eq_mul]
    rw [h1, hnorm_A, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have : star (cA j) * (cA j * ((hA.eigenvalues₀ j.1 : ℝ) : ℂ)) =
        ((hA.eigenvalues₀ j.1 * ‖cA j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, RCLike.star_def, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [this, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone j.2) (sq_nonneg _)
  have hnorm_B : (star (f_B cB) ⬝ᵥ f_B cB).re = ∑ j : I_B, ‖cB j‖ ^ 2 := by
    have h1 : star (f_B cB) ⬝ᵥ f_B cB = ∑ j : I_B, star (cB j) * (star (v_B j) ⬝ᵥ f_B cB) := by
      change star (∑ j : I_B, cB j • v_B j) ⬝ᵥ f_B cB = _
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_dotProduct, smul_eq_mul]
    rw [h1]
    simp_rw [hfB_proj, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : star (cB j) * cB j = ((‖cB j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hquad_B : (star (f_B cB) ⬝ᵥ (B *ᵥ f_B cB)).re ≤
      hB.eigenvalues₀ k * (star (f_B cB) ⬝ᵥ f_B cB).re := by
    have hBv : B *ᵥ f_B cB = f_B (fun j => cB j * ((hB.eigenvalues₀ j.1 : ℝ) : ℂ)) := by
      change B *ᵥ (∑ j : I_B, cB j • v_B j) = ∑ j : I_B, (cB j * ((hB.eigenvalues₀ j.1 : ℝ) : ℂ)) • v_B j
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
      have heig := hB.mulVec_eigenvectorBasis (e j.1)
      rw [hevB j.1] at heig
      change cB j • (B *ᵥ (hB.eigenvectorBasis (e j.1)).ofLp) = _
      rw [heig]
      ext i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, v_B]
      ring
    have h1 : star (f_B cB) ⬝ᵥ (B *ᵥ f_B cB) =
        ∑ j : I_B, star (cB j) * (cB j * ((hB.eigenvalues₀ j.1 : ℝ) : ℂ)) := by
      rw [hBv]
      change star (∑ j : I_B, cB j • v_B j) ⬝ᵥ _ = _
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_dotProduct, hfB_proj, smul_eq_mul]
    rw [h1, hnorm_B, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have : star (cB j) * (cB j * ((hB.eigenvalues₀ j.1 : ℝ) : ℂ)) =
        ((hB.eigenvalues₀ j.1 * ‖cB j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, RCLike.star_def, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [this, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone j.2) (sq_nonneg _)
  rw [hxB] at hquad_B
  have hAB : (star (f_A cA) ⬝ᵥ (A *ᵥ f_A cA)).re ≤ (star (f_A cA) ⬝ᵥ (B *ᵥ f_A cA)).re := by
    have hq := hle.re_dotProduct_nonneg (f_A cA)
    change 0 ≤ (star (f_A cA) ⬝ᵥ ((B - A) *ᵥ f_A cA)).re at hq
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hq
    linarith
  have hcomb : hA.eigenvalues₀ k * (star (f_A cA) ⬝ᵥ f_A cA).re ≤
      hB.eigenvalues₀ k * (star (f_A cA) ⬝ᵥ f_A cA).re :=
    le_trans hquad_A (le_trans hAB hquad_B)
  exact le_of_mul_le_mul_right hcomb hnorm_pos

theorem hermitian_eigenvalues_mono {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : LoewnerLE A B) (i : idx) :
    hA.eigenvalues i ≤ hB.eigenvalues i := by
  unfold Matrix.IsHermitian.eigenvalues
  exact hermitian_eigenvalues₀_mono hA hB hle _

/-- Antotonicity of `ℓ_p` quasi-norms `(∑_i μ_i^q)^{1/q} ≤ (∑_i μ_i^p)^{1/p}` for `0 < p ≤ q`
and non-negative weights `μ_i ≥ 0`. -/
lemma lp_quasiNorm_antitone {idx : Type*} [Fintype idx]
    (μ : idx → ℝ) (hμ : ∀ i, 0 ≤ μ i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i : idx, (μ i) ^ q) ^ (1 / q) ≤ (∑ i : idx, (μ i) ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases hsum0 : ∑ i : idx, (μ i) ^ p = 0
  · have hμ0 : ∀ i : idx, μ i = 0 := by
      intro i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Real.rpow_nonneg (hμ j) p)).mp hsum0 i (Finset.mem_univ i)
      by_contra hne
      have hpos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm hne)
      linarith [Real.rpow_pos_of_pos hpos p]
    have hsumq0 : ∑ i : idx, (μ i) ^ q = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hμ0 i, Real.zero_rpow hq.ne']
    rw [hsum0, hsumq0, Real.zero_rpow (one_div_ne_zero hq.ne'),
      Real.zero_rpow (one_div_ne_zero hp.ne')]
  · have hsum_pos : 0 < ∑ i : idx, (μ i) ^ p :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hμ i) p) (Ne.symm hsum0)
    let Sp := (∑ i : idx, (μ i) ^ p) ^ (1 / p)
    have hSp_pos : 0 < Sp := Real.rpow_pos_of_pos hsum_pos _
    have hSp_p : Sp ^ p = ∑ i : idx, (μ i) ^ p := by
      dsimp only [Sp]
      rw [← Real.rpow_mul (le_of_lt hsum_pos), one_div_mul_cancel hp.ne', Real.rpow_one]
    let τ : idx → ℝ := fun i => μ i / Sp
    have hτ_nn : ∀ i, 0 ≤ τ i := fun i => div_nonneg (hμ i) (le_of_lt hSp_pos)
    have hτ_sum : ∑ i : idx, (τ i) ^ p = 1 := by
      have hdiv : ∀ i : idx, (τ i) ^ p = (μ i) ^ p / Sp ^ p := fun i =>
        Real.div_rpow (hμ i) (le_of_lt hSp_pos) p
      simp_rw [hdiv, ← Finset.sum_div, hSp_p]
      exact div_self hsum_pos.ne'
    have hτ_le1 : ∀ i : idx, τ i ≤ 1 := by
      intro i
      have hi : (τ i) ^ p ≤ 1 := by
        rw [← hτ_sum]
        exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hτ_nn j) p) (Finset.mem_univ i)
      by_contra hgt
      linarith [Real.one_lt_rpow (not_le.mp hgt) hp]
    have hτ_q_le_p : ∀ i : idx, (τ i) ^ q ≤ (τ i) ^ p := by
      intro i
      by_cases h0 : τ i = 0
      · rw [h0, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne']
      · have hpos : 0 < τ i := lt_of_le_of_ne (hτ_nn i) (Ne.symm h0)
        rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hpq (Real.log_nonpos (le_of_lt hpos) (hτ_le1 i)))
    have hsum_τq : ∑ i : idx, (τ i) ^ q ≤ 1 := by
      rw [← hτ_sum]
      exact Finset.sum_le_sum fun i _ => hτ_q_le_p i
    have hsum_μq : ∑ i : idx, (μ i) ^ q ≤ Sp ^ q := by
      have hSpq_pos : 0 < Sp ^ q := Real.rpow_pos_of_pos hSp_pos q
      have hdiv : (∑ i : idx, (μ i) ^ q) / Sp ^ q ≤ 1 := by
        rw [Finset.sum_div]
        have : ∀ i : idx, (μ i) ^ q / Sp ^ q = (τ i) ^ q := fun i =>
          (Real.div_rpow (hμ i) (le_of_lt hSp_pos) q).symm
        simp_rw [this]
        exact hsum_τq
      exact (div_le_one hSpq_pos).mp hdiv
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hμ i) q) hsum_μq
      (le_of_lt (one_div_pos.mpr hq))
    rwa [← Real.rpow_mul (le_of_lt hSp_pos), mul_one_div_cancel hq.ne', Real.rpow_one] at hrpow

/-- Lower Loewner bound `exp(-w H_ρ) • supportProj ρ ≤ psdRpow ρ w` for `w ≥ 0`. -/
lemma minPosNegLog_lower_loewner {idx : Type*} [Fintype idx] [DecidableEq idx]
    (ρ : Matrix idx idx ℂ) (hρ : ρ.PosSemidef) {w : ℝ} (hw : 0 ≤ w) :
    LoewnerLE ((Real.exp (-w * minPosNegLog ρ hρ) : ℂ) • supportProj ρ hρ) (psdRpow ρ hρ w) := by
  unfold supportProj psdRpow Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply]
  obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ,
      U = (hρ.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) := ⟨_, rfl⟩
  have hst : star (hρ.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
      (hρ.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
  rw [hst, ← hU_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, LoewnerLE,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  let ev := hρ.isHermitian.eigenvalues
  let Hρ := minPosNegLog ρ hρ
  have hsub : diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then x ^ w else 0) ∘ ev) -
      (Real.exp (-w * Hρ) : ℂ) •
        diagonal (RCLike.ofReal ∘ (fun x => if 0 < x then 1 else 0) ∘ ev) =
      diagonal (fun i =>
        (((if 0 < ev i then (ev i) ^ w - Real.exp (-w * Hρ) else 0 : ℝ)) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Function.comp_apply]
      by_cases hp : 0 < ev i <;> simp [hp, Hρ]
    · simp [hij]
  rw [hsub]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hnn : (0 : ℝ) ≤ if 0 < ev i then (ev i) ^ w - Real.exp (-w * Hρ) else 0 := by
    split_ifs with hp
    · have hi_mem : i ∈ Finset.univ.filter (fun j : idx => 0 < ev j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
      have hH_ge : -Real.log (ev i) ≤ Hρ := by
        dsimp only [Hρ, minPosNegLog]
        rw [dif_pos ⟨i, hi_mem⟩]
        exact Finset.le_sup' (fun j => -Real.log (ev j)) hi_mem
      have hexp_le : Real.exp (-w * Hρ) ≤ (ev i) ^ w := by
        rw [Real.rpow_def_of_pos hp]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hH_ge hw
        linarith
      exact sub_nonneg.mpr hexp_le
    · exact le_refl 0
  change (0 : ℂ) ≤ (((if 0 < ev i then (ev i) ^ w - Real.exp (-w * Hρ) else 0 : ℝ)) : ℂ)
  exact_mod_cast hnn

/-- Eigenvalue multiset invariance of `Mᴴ * M` under `M ↦ Mᴴ`. -/
lemma conjTranspose_mul_self_eigenvalues_multiset {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) :
    Multiset.map (Matrix.posSemidef_conjTranspose_mul_self Mᴴ).isHermitian.eigenvalues
      Finset.univ.val =
    Multiset.map (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues
      Finset.univ.val := by
  have hchar : (Mᴴᴴ * Mᴴ).charpoly = (Mᴴ * M).charpoly := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.charpoly_mul_comm]
  have hr1 := (Matrix.posSemidef_conjTranspose_mul_self Mᴴ).isHermitian.roots_charpoly_eq_eigenvalues
  have hr2 := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.roots_charpoly_eq_eigenvalues
  have hEqC : Multiset.map
      (Complex.ofReal ∘ (Matrix.posSemidef_conjTranspose_mul_self Mᴴ).isHermitian.eigenvalues)
      Finset.univ.val =
      Multiset.map
      (Complex.ofReal ∘ (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues)
      Finset.univ.val := by
    change Multiset.map (RCLike.ofReal ∘ _) _ = Multiset.map (RCLike.ofReal ∘ _) _
    rw [← hr1, ← hr2, hchar]
  have hRe := congr_arg (Multiset.map Complex.re) hEqC
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hRe
  exact hRe

lemma schattenSum_conjTranspose {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (r : ℝ) :
    schattenSum Mᴴ r = schattenSum M r := by
  have hm := congr_arg (fun m => (Multiset.map (fun t => (Real.sqrt t) ^ r) m).sum)
    (conjTranspose_mul_self_eigenvalues_multiset M)
  simpa only [schattenSum, singularValues, Finset.sum, Multiset.map_map, Function.comp_def] using hm

lemma opNormSq_conjTranspose {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) :
    opNormSq Mᴴ = opNormSq M := by
  unfold opNormSq
  split_ifs with h
  · have hm := conjTranspose_mul_self_eigenvalues_multiset M
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have hmem : (Matrix.posSemidef_conjTranspose_mul_self Mᴴ).isHermitian.eigenvalues i ∈
          Multiset.map (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues
            Finset.univ.val := by
        rw [← hm]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      rcases Multiset.mem_map.mp hmem with ⟨j, _, hdj⟩
      rw [← hdj]
      exact Finset.le_sup' _ (Finset.mem_univ j)
    · rw [Finset.sup'_le_iff]
      intro j _
      have hmem : (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j ∈
          Multiset.map (Matrix.posSemidef_conjTranspose_mul_self Mᴴ).isHermitian.eigenvalues
            Finset.univ.val := by
        rw [hm]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
      rcases Multiset.mem_map.mp hmem with ⟨i, _, hij⟩
      rw [← hij]
      exact Finset.le_sup' _ (Finset.mem_univ i)
  · rfl

/-- Swapped binary experiment `(B, A)`. -/
def BinaryExperiment.swap {idx : Type*} [Fintype idx] [DecidableEq idx]
    (X : BinaryExperiment idx) : BinaryExperiment idx where
  state0 := X.state1
  state1 := X.state0
  h0 := X.h1
  h1 := X.h0

lemma BinaryExperiment.nonOrthogonal_swap {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal) : X.swap.NonOrthogonal := by
  intro h0
  apply hX
  dsimp only [BinaryExperiment.swap] at h0
  rwa [Matrix.trace_mul_comm]

lemma experimentSpectralFn_swap {idx : Type*} [Fintype idx] [DecidableEq idx]
    (X : BinaryExperiment idx) (u v : ℝ) :
    experimentSpectralFn X.swap (v, u) = experimentSpectralFn X (u, v) := by
  unfold experimentSpectralFn BinaryExperiment.swap
  dsimp only
  rw [add_comm v u]
  split_ifs with huv0
  · have hconj : supportProj X.state1 X.h1.1 * supportProj X.state0 X.h0.1 =
        (supportProj X.state0 X.h0.1 * supportProj X.state1 X.h1.1)ᴴ := by
      rw [Matrix.conjTranspose_mul,
        (supportProj_isHermitian X.state0 X.h0.1).eq,
        (supportProj_isHermitian X.state1 X.h1.1).eq]
    rw [hconj, opNormSq_conjTranspose]
  · have hconj : psdRpow X.state1 X.h1.1 (v / 2) * psdRpow X.state0 X.h0.1 (u / 2) =
        (psdRpow X.state0 X.h0.1 (u / 2) * psdRpow X.state1 X.h1.1 (v / 2))ᴴ := by
      rw [Matrix.conjTranspose_mul,
        (psdRpow_isHermitian X.state0 X.h0.1 (u / 2)).eq,
        (psdRpow_isHermitian X.state1 X.h1.1 (v / 2)).eq]
    rw [hconj, schattenSum_conjTranspose]

/-- First-coordinate upper increment bound on `[0, 1]^2`:
`g_X(w₁, w₂) - g_X(0, w₂) ≤ w₁ * H_{X_0}`. -/
theorem experimentSpectralFn_sub_first_zero_le {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Icc (0 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (0 : ℝ) 1) :
    experimentSpectralFn X (w₁, w₂) - experimentSpectralFn X (0, w₂) ≤
      w₁ * minPosNegLog X.state0 X.h0.1 := by
  by_cases hw₁0 : w₁ = 0
  · subst hw₁0; simp
  have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁.1 (Ne.symm hw₁0)
  have : Nonempty idx := by
    by_contra hem; rw [not_nonempty_iff] at hem; apply hX; simp [Matrix.trace]
  let HA := minPosNegLog X.state0 X.h0.1
  obtain ⟨K, hK_def⟩ : ∃ K : Matrix idx idx ℂ, K = psdRpow X.state1 X.h1.1 (w₂ / 2) := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀_def⟩ : ∃ P₀ : Matrix idx idx ℂ, P₀ = supportProj X.state0 X.h0.1 := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁_def⟩ : ∃ P₁ : Matrix idx idx ℂ, P₁ = psdRpow X.state0 X.h0.1 (w₁ / 2) := ⟨_, rfl⟩
  let M₀ := P₀ * K
  let M₁ := P₁ * K
  have hM₀_sq : M₀ᴴ * M₀ = Kᴴ * supportProj X.state0 X.h0.1 * K := by
    have hP₀_herm : P₀.IsHermitian := by rw [hP₀_def]; exact supportProj_isHermitian _ _
    have hidem : P₀ * P₀ = supportProj X.state0 X.h0.1 := by
      rw [hP₀_def, ← psdRpow_zero_eq_supportProj, psdRpow_mul_psdRpow, add_zero]
    dsimp only [M₀]
    rw [Matrix.conjTranspose_mul, hP₀_herm.eq]
    calc (Kᴴ * P₀) * (P₀ * K) = Kᴴ * (P₀ * P₀) * K := by simp only [Matrix.mul_assoc]
      _ = Kᴴ * supportProj X.state0 X.h0.1 * K := by rw [hidem]
  have hM₁_sq : M₁ᴴ * M₁ = Kᴴ * psdRpow X.state0 X.h0.1 w₁ * K := by
    have hP₁_herm : P₁.IsHermitian := by rw [hP₁_def]; exact psdRpow_isHermitian _ _ _
    have hadd : P₁ * P₁ = psdRpow X.state0 X.h0.1 w₁ := by
      rw [hP₁_def, psdRpow_mul_psdRpow, add_halves]
    dsimp only [M₁]
    rw [Matrix.conjTranspose_mul, hP₁_herm.eq]
    calc (Kᴴ * P₁) * (P₁ * K) = Kᴴ * (P₁ * P₁) * K := by simp only [Matrix.mul_assoc]
      _ = Kᴴ * psdRpow X.state0 X.h0.1 w₁ * K := by rw [hadd]
  let c := Real.exp (-w₁ * HA)
  have hc_pos : 0 < c := Real.exp_pos _
  have hLoew : LoewnerLE ((c : ℂ) • (M₀ᴴ * M₀)) (M₁ᴴ * M₁) := by
    have h1 := loewnerLE_conjTranspose_mul_mul
      (minPosNegLog_lower_loewner X.state0 X.h0.1 hw₁.1) Kᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul] at h1
    rwa [← hM₀_sq, ← hM₁_sq] at h1
  let hPSD₀ := Matrix.posSemidef_conjTranspose_mul_self M₀
  let hPSD₁ := Matrix.posSemidef_conjTranspose_mul_self M₁
  have hcPSD : ((c : ℂ) • (M₀ᴴ * M₀)).PosSemidef := hPSD₀.smul (by exact_mod_cast le_of_lt hc_pos)
  have hU₀_mem : (hPSD₀.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) ∈
      Matrix.unitaryGroup idx ℂ := hPSD₀.isHermitian.eigenvectorUnitary.2
  have hspec₀ : (c : ℂ) • (M₀ᴴ * M₀) =
      (hPSD₀.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun j => ((c * hPSD₀.isHermitian.eigenvalues j : ℝ) : ℂ)) *
      (hPSD₀.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
    have hs := hPSD₀.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    conv_lhs => rw [hs]
    have hst : star (hPSD₀.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ) =
        (hPSD₀.isHermitian.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
    rw [hst, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  by_cases hw₂0 : w₂ = 0
  · subst hw₂0
    have hK_eq : K = supportProj X.state1 X.h1.1 := by
      rw [hK_def, zero_div, psdRpow_zero_eq_supportProj]
    have hM₀_eq : M₀ = supportProj X.state0 X.h0.1 * supportProj X.state1 X.h1.1 := by
      dsimp only [M₀]; rw [hP₀_def, hK_eq]
    have hM₁_eq : M₁ = psdRpow X.state0 X.h0.1 (w₁ / 2) * psdRpow X.state1 X.h1.1 (0 / 2) := by
      dsimp only [M₁]; rw [hP₁_def, hK_def]
    have hop_pos : 0 < opNormSq M₀ := by
      rw [hM₀_eq]
      have hp := experimentSpectralFn_pos_arg hX (u := 0) (v := 0)
        ⟨le_refl 0, zero_le_one⟩ ⟨le_refl 0, zero_le_one⟩
      simpa using hp
    have hop_le : c * opNormSq M₀ ≤ opNormSq M₁ := by
      have hsup := hermitian_sup_eigenvalues_eq hcPSD.isHermitian hU₀_mem
        (fun j => c * hPSD₀.isHermitian.eigenvalues j) hspec₀ id
      simp only [id_eq] at hsup
      unfold opNormSq
      rw [dif_pos Finset.univ_nonempty, dif_pos Finset.univ_nonempty]
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        hPSD₀.isHermitian.eigenvalues
      rw [hj₀_eq]
      have h1 : c * hPSD₀.isHermitian.eigenvalues j₀ ≤
          Finset.univ.sup' Finset.univ_nonempty hcPSD.isHermitian.eigenvalues := by
        rw [hsup]
        exact Finset.le_sup' (fun j => c * hPSD₀.isHermitian.eigenvalues j) hj₀
      refine le_trans h1 ?_
      rw [Finset.sup'_le_iff]
      intro i hi
      exact le_trans (hermitian_eigenvalues_mono hcPSD.isHermitian hPSD₁.isHermitian hLoew i)
        (Finset.le_sup' hPSD₁.isHermitian.eigenvalues hi)
    have hSch_ge : Real.exp (-HA) * (opNormSq M₀) ^ (1 / w₁) ≤ schattenSum M₁ (2 / w₁) := by
      obtain ⟨i₁, hi₁, hi₁_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        hPSD₁.isHermitian.eigenvalues
      have hop₁_eq : opNormSq M₁ = hPSD₁.isHermitian.eigenvalues i₁ := by
        unfold opNormSq; rw [dif_pos Finset.univ_nonempty, hi₁_eq]
      have hsingle : (singularValues M₁ i₁) ^ (2 / w₁) ≤ schattenSum M₁ (2 / w₁) :=
        Finset.single_le_sum (fun j _ => Real.rpow_nonneg (singularValues_nonneg M₁ j) _) hi₁
      have hσ_eq : (singularValues M₁ i₁) ^ (2 / w₁) = (opNormSq M₁) ^ (1 / w₁) := by
        unfold singularValues
        rw [← hop₁_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (opNormSq_nonneg M₁)]
        congr 1; ring
      have hc_pow : (c * opNormSq M₀) ^ (1 / w₁) ≤ (opNormSq M₁) ^ (1 / w₁) :=
        Real.rpow_le_rpow (mul_nonneg (le_of_lt hc_pos) (le_of_lt hop_pos)) hop_le
          (le_of_lt (one_div_pos.mpr hw₁_pos))
      have hc_eval : (c * opNormSq M₀) ^ (1 / w₁) = Real.exp (-HA) * (opNormSq M₀) ^ (1 / w₁) := by
        rw [Real.mul_rpow (le_of_lt hc_pos) (le_of_lt hop_pos)]
        congr 1
        dsimp only [c]
        rw [← Real.exp_mul]
        congr 1
        field_simp [hw₁_pos.ne']
      rw [hc_eval, ← hσ_eq] at hc_pow
      exact le_trans hc_pow hsingle
    have hLHS_pos : 0 < Real.exp (-HA) * (opNormSq M₀) ^ (1 / w₁) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hop_pos _)
    have hlog := Real.log_le_log hLHS_pos hSch_ge
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hop_pos _).ne',
      Real.log_exp, Real.log_rpow hop_pos] at hlog
    unfold experimentSpectralFn
    have hnot : ¬ (w₁ ≤ 0) := not_le.mpr hw₁_pos
    simp only [add_zero, hnot, le_refl, ↓reduceIte]
    rw [← hM₁_eq, ← hM₀_eq]
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hw₁_pos)
    have hcalc : w₁ * (-HA + 1 / w₁ * Real.log (opNormSq M₀)) =
        -w₁ * HA + Real.log (opNormSq M₀) := by
      field_simp [hw₁_pos.ne']
    rw [hcalc] at hmul
    dsimp only [HA] at hmul
    linarith
  · have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂.1 (Ne.symm hw₂0)
    have hw₁₂_pos : 0 < w₁ + w₂ := add_pos hw₁_pos hw₂_pos
    let p := 1 / (w₁ + w₂)
    let q := 1 / w₂
    have hp_pos : 0 < p := one_div_pos.mpr hw₁₂_pos
    have hq_pos : 0 < q := one_div_pos.mpr hw₂_pos
    have hpq : p ≤ q := one_div_le_one_div_of_le hw₂_pos (by linarith)
    have hM₀_eq' : M₀ = supportProj X.state0 X.h0.1 * psdRpow X.state1 X.h1.1 (w₂ / 2) := by
      dsimp only [M₀]; rw [hP₀_def, hK_def]
    have hM₁_eq' : M₁ = psdRpow X.state0 X.h0.1 (w₁ / 2) * psdRpow X.state1 X.h1.1 (w₂ / 2) := by
      dsimp only [M₁]; rw [hP₁_def, hK_def]
    have hSch₀_eq : schattenSum M₀ (2 / w₂) =
        ∑ i : idx, (hPSD₀.isHermitian.eigenvalues i) ^ q := by
      unfold schattenSum singularValues
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hPSD₀.eigenvalues_nonneg i)]
      dsimp only [q]; congr 1; ring
    have hSch₁_eq : schattenSum M₁ (2 / (w₁ + w₂)) =
        ∑ i : idx, (hPSD₁.isHermitian.eigenvalues i) ^ p := by
      unfold schattenSum singularValues
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hPSD₁.eigenvalues_nonneg i)]
      dsimp only [p]; congr 1; ring
    have hsum_le : c ^ p * ∑ i : idx, (hPSD₀.isHermitian.eigenvalues i) ^ p ≤
        ∑ i : idx, (hPSD₁.isHermitian.eigenvalues i) ^ p := by
      have h1 := hermitian_sum_eigenvalues_eq hcPSD.isHermitian hU₀_mem
        (fun j => c * hPSD₀.isHermitian.eigenvalues j) hspec₀ (fun t => t ^ p)
      have h2 : ∑ j : idx, (c * hPSD₀.isHermitian.eigenvalues j) ^ p =
          c ^ p * ∑ j : idx, (hPSD₀.isHermitian.eigenvalues j) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ =>
          Real.mul_rpow (le_of_lt hc_pos) (hPSD₀.eigenvalues_nonneg j)
      rw [← h2, ← h1]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Real.rpow_le_rpow (hcPSD.eigenvalues_nonneg i)
        (hermitian_eigenvalues_mono hcPSD.isHermitian hPSD₁.isHermitian hLoew i)
        (le_of_lt hp_pos)
    have hpow_le : c * (∑ i : idx, (hPSD₀.isHermitian.eigenvalues i) ^ p) ^ (1 / p) ≤
        (∑ i : idx, (hPSD₁.isHermitian.eigenvalues i) ^ p) ^ (1 / p) := by
      have hr := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hc_pos) p)
          (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hPSD₀.eigenvalues_nonneg i) p))
        hsum_le (le_of_lt (one_div_pos.mpr hp_pos))
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hc_pos) p)
          (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hPSD₀.eigenvalues_nonneg i) p),
        ← Real.rpow_mul (le_of_lt hc_pos), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
      exact hr
    have hlp := lp_quasiNorm_antitone hPSD₀.isHermitian.eigenvalues
      hPSD₀.eigenvalues_nonneg hp_pos hpq
    have hcomb : c * (schattenSum M₀ (2 / w₂)) ^ w₂ ≤
        (schattenSum M₁ (2 / (w₁ + w₂))) ^ (w₁ + w₂) := by
      have h1p : 1 / p = w₁ + w₂ := one_div_one_div _
      have h1q : 1 / q = w₂ := one_div_one_div _
      rw [hSch₀_eq, hSch₁_eq, ← h1p, ← h1q]
      exact le_trans (mul_le_mul_of_nonneg_left hlp (le_of_lt hc_pos)) hpow_le
    have hSch₀_pos : 0 < schattenSum M₀ (2 / w₂) := by
      have hp := experimentSpectralFn_pos_arg hX (u := 0) (v := w₂)
        ⟨le_refl 0, zero_le_one⟩ hw₂
      have hnot0 : ¬ ((0 : ℝ) + w₂ ≤ 0) := by linarith
      rw [if_neg hnot0, zero_add, zero_div, psdRpow_zero_eq_supportProj, ← hM₀_eq'] at hp
      exact hp
    have hSch₁_pos : 0 < schattenSum M₁ (2 / (w₁ + w₂)) := by
      have hp := experimentSpectralFn_pos_arg hX (u := w₁) (v := w₂) hw₁ hw₂
      have hnot1 : ¬ (w₁ + w₂ ≤ 0) := by linarith
      rw [if_neg hnot1, ← hM₁_eq'] at hp
      exact hp
    have hLHS_pos : 0 < c * (schattenSum M₀ (2 / w₂)) ^ w₂ :=
      mul_pos hc_pos (Real.rpow_pos_of_pos hSch₀_pos w₂)
    have hlog := Real.log_le_log hLHS_pos hcomb
    rw [Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hSch₀_pos w₂).ne',
      Real.log_rpow hSch₀_pos, Real.log_rpow hSch₁_pos] at hlog
    have hc_log : Real.log c = -w₁ * HA := Real.log_exp _
    rw [hc_log] at hlog
    unfold experimentSpectralFn
    have hnot1 : ¬ (w₁ + w₂ ≤ 0) := not_le.mpr hw₁₂_pos
    have hnot0 : ¬ (w₂ ≤ 0) := not_le.mpr hw₂_pos
    simp only [zero_add, zero_div, hnot1, hnot0, ↓reduceIte, psdRpow_zero_eq_supportProj]
    rw [← hM₁_eq', ← hM₀_eq']
    dsimp only [HA] at hlog
    linarith

/-- Second-coordinate upper increment bound on `[0, 1]^2`:
`g_X(w₁, w₂) - g_X(w₁, 0) ≤ w₂ * H_{X_1}`. -/
theorem experimentSpectralFn_sub_second_zero_le {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Icc (0 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (0 : ℝ) 1) :
    experimentSpectralFn X (w₁, w₂) - experimentSpectralFn X (w₁, 0) ≤
      w₂ * minPosNegLog X.state1 X.h1.1 := by
  have h := experimentSpectralFn_sub_first_zero_le (BinaryExperiment.nonOrthogonal_swap hX) hw₂ hw₁
  rw [experimentSpectralFn_swap X w₁ w₂, experimentSpectralFn_swap X w₁ 0] at h
  exact h

end BlockDiagMemory
