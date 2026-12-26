module

public import ZeroInterDuality.SymmetricCompression
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Joint-Exponent Quantum Fidelity and Complete Two-Parameter Legendre–Fenchel Spectral Duality

This module formalizes Pillar I of the asymptotic and catalytic conversion theory for binary
quantum statistical experiments:
1. **Support Zero-Intersection Criterion**: for any two non-orthogonal orthogonal projections
   `Π_A, Π_B` (`Π_A * Π_B ≠ 0`) on a finite-dimensional complex Hilbert space,
   `range(Π_A) ∩ range(Π_B) = {0} ↔ ‖Π_A Π_B‖_op < 1 ↔ -2 log ‖Π_A Π_B‖_op > 0`.
2. **Finite-Block Joint-Exponent Spectral Overlap Sandwich**: on any `D`-dimensional block at
   normalization scale `n ≥ 1`, the maximum negative-log squared fidelity `U_n(A, B; x, y)` under
   dual spectral-truncation thresholds `0 ≼ P ≼ e^{n x} A`, `0 ≼ Q ≼ e^{n y} B`, `Tr P ≤ 1`, `Tr Q ≤ 1`
   and the two-parameter spectral log-moment satisfy two-sided `O((log D)/n)` sandwich bounds
   against the discrete eigenbasis overlap envelope `L_n(x, y)`.
3. **Uniform Limit & Complete Two-Way Legendre–Fenchel Spectral Duality**: for any valid
   non-orthogonal binary quantum experiment `X = (A, B)`, `U_{X, n} → U_X` uniformly on `[0, ∞)²`,
   `U_X` is continuous, jointly convex, coordinatewise antitone, and separately `1`-Lipschitz,
   `g_X` is jointly concave on `[0, 1]²`, additive under tensor products, and monotone under
   common `CPTPMap` channels, with exact two-way Legendre–Fenchel duality:
   `U_X(x, y) = sup_{0 ≤ u, v ≤ 1} {g_X(u, v) - u x - v y}` and
   `g_X(u, v) = inf_{x, y ≥ 0} {U_X(x, y) + u x + v y}`,
   together with `U_X(0, 0) = g_X(1, 1) = -2 log F(A, B)` and
   `U_X(x, y) ≥ g_X(0, 0) = -2 log ‖Π_A Π_B‖_op`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ZeroInterDuality

open Matrix BigOperators
open scoped ComplexConjugate

lemma norm_ofReal_eq_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  have hsq : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_ofReal, sq]
  have hrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr] at hrt

/-! ## 1. Support Orthogonal Projections and Zero-Intersection Criterion -/

lemma isOrthProj_supportProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    IsOrthProj (supportProj A) :=
  ⟨supportProj_isHermitian hA, supportProj_idem hA⟩

lemma mul_supportProj_self_psd {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) :
    P * supportProj P = P := by
  have h := congrArg Matrix.conjTranspose (supportProj_mul_self_psd hP)
  rw [conjTranspose_mul, hP.1.eq, (supportProj_isHermitian hP.1).eq] at h
  exact h

lemma supportProj_eq_zero_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPSD P) :
    supportProj P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    have h := supportProj_mul_self_psd hP
    rw [h0, Matrix.zero_mul] at h
    exact h.symm
  · rintro rfl
    have hdiag0 : (0 : Matrix (Fin d) (Fin d) ℂ) =
        (1 : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun _ : Fin d => ((0 : ℝ) : ℂ)) *
        (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp
    unfold supportProj
    rw [matPosRpow_eq_of_unitary_diag isHermitian_zero
      (by simp : (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * 1 = 1)
      (by simp : (1 : Matrix (Fin d) (Fin d) ℂ) * 1ᴴ = 1)
      (fun _ => 0) hdiag0 0]
    simp

lemma matrix_eq_zero_of_trace_mul_conjTranspose_re_zero {d m : ℕ}
    {M : Matrix (Fin d) (Fin m) ℂ} (htr : (Matrix.trace (M * Mᴴ)).re = 0) :
    M = 0 := by
  ext i j
  have hsum : (Matrix.trace (M * Mᴴ)).re =
      ∑ a : Fin d, ∑ b : Fin m, Complex.normSq (M a b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, self_mul_conj_eq_normSq, Complex.ofReal_re]
  rw [hsum] at htr
  have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)).mp htr i (Finset.mem_univ i)
  have hb0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => Complex.normSq_nonneg _)).mp ha0 j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hb0

/-- Two PSD matrices have strictly positive trace inner product `Tr(A B) > 0` if and only if
    the product of their support projections is nonzero (`Π_A Π_B ≠ 0`). -/
lemma trace_mul_re_pos_iff_supportProj_mul_ne_zero {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    0 < (Matrix.trace (A * B)).re ↔ supportProj A * supportProj B ≠ 0 := by
  have hsqA_H : (psdSqrt A)ᴴ = psdSqrt A := (isPSD_matPosRpow hA.1 (1 / 2)).1.eq
  have hsqB_H : (psdSqrt B)ᴴ = psdSqrt B := (isPSD_matPosRpow hB.1 (1 / 2)).1.eq
  let T : Matrix (Fin d) (Fin d) ℂ := psdSqrt A * psdSqrt B
  have htr_eq : Matrix.trace (A * B) = Matrix.trace (T * Tᴴ) := by
    dsimp [T]
    rw [conjTranspose_mul, hsqA_H, hsqB_H]
    calc
      Matrix.trace (A * B)
          = Matrix.trace ((psdSqrt A * psdSqrt A) * (psdSqrt B * psdSqrt B)) := by
              rw [psdSqrt_mul_self hA, psdSqrt_mul_self hB]
      _ = Matrix.trace (psdSqrt A * (psdSqrt B * psdSqrt B * psdSqrt A)) := by
            have hc := Matrix.trace_mul_comm (psdSqrt A)
              (psdSqrt A * (psdSqrt B * psdSqrt B))
            simpa [Matrix.mul_assoc] using hc
      _ = Matrix.trace (psdSqrt A * psdSqrt B * (psdSqrt B * psdSqrt A)) := by
            simp [Matrix.mul_assoc]
  constructor
  · intro hpos h0
    have hAB0 : A * B = 0 := by
      calc
        A * B = (A * supportProj A) * (supportProj B * B) := by
          rw [mul_supportProj_self_psd hA, supportProj_mul_self_psd hB]
        _ = A * (supportProj A * supportProj B) * B := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    rw [hAB0, trace_zero, Complex.zero_re] at hpos
    linarith
  · intro hne
    by_contra hnp
    have htr_nn : 0 ≤ (Matrix.trace (T * Tᴴ)).re :=
      (isPSD_mul_conjTranspose T).trace_re_nonneg
    have htr0 : (Matrix.trace (T * Tᴴ)).re = 0 := by
      have hre := congrArg Complex.re htr_eq
      linarith
    have hT0 : T = 0 := matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr0
    apply hne
    calc
      supportProj A * supportProj B
          = (psdPinverseSqrt A * psdSqrt A) * (psdSqrt B * psdPinverseSqrt B) := by
              rw [pinverseSqrt_mul_psdSqrt hA, psdSqrt_mul_pinverseSqrt hB]
      _ = psdPinverseSqrt A * T * psdPinverseSqrt B := by simp [T, Matrix.mul_assoc]
      _ = 0 := by rw [hT0]; simp

lemma opNorm_pos_iff_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} :
    0 < opNorm M ↔ M ≠ 0 := by
  by_cases hd : 0 < d
  · simp only [opNorm, hd, ↓reduceDIte]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    constructor
    · intro hpos h0
      subst h0
      let hMM0 : ((0 : Matrix (Fin d) (Fin d) ℂ) * 0ᴴ).IsHermitian :=
        (isPSD_mul_conjTranspose (0 : Matrix (Fin d) (Fin d) ℂ)).1
      have hsup0 : Finset.univ.sup' hne (fun i => max (hMM0.eigenvalues i) 0) = 0 := by
        apply le_antisymm
        · refine Finset.sup'_le hne _ fun i _ => ?_
          have htr := isHermitian_spectral_eq hMM0
          simp only [conjTranspose_zero, Matrix.mul_zero] at htr
          have hd_zero := (unitary_diag_fun_eq
            (by simp : (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * 1 = 1)
            (by simp : (1 : Matrix (Fin d) (Fin d) ℂ) * 1ᴴ = 1)
            (unitary_conjTranspose_mul hMM0.eigenvectorUnitary)
            (unitary_mul_conjTranspose hMM0.eigenvectorUnitary)
            (fun _ => 0) hMM0.eigenvalues (by simpa using htr) (fun t => max t 0)).2
          simp only [max_self, Finset.sum_const_zero] at hd_zero
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp
            hd_zero.symm i (Finset.mem_univ i)
          exact le_of_eq hi0
        · exact le_trans (le_max_right _ _)
            (Finset.le_sup' (fun k => max (hMM0.eigenvalues k) 0) (Finset.mem_univ ⟨0, hd⟩))
      change 0 < Real.sqrt (Finset.univ.sup' hne (fun i => max (hMM0.eigenvalues i) 0)) at hpos
      rw [hsup0, Real.sqrt_zero] at hpos
      linarith
    · intro hM_ne
      let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
      rw [Real.sqrt_pos]
      by_contra hnp
      have hall0 : ∀ i : Fin d, hMM.eigenvalues i = 0 := by
        intro i
        have hnn := (isPSD_mul_conjTranspose M).eigenvalues_nonneg i
        have hle : max (hMM.eigenvalues i) 0 ≤ 0 :=
          le_trans (Finset.le_sup' (fun k => max (hMM.eigenvalues k) 0) (Finset.mem_univ i))
            (not_lt.mp hnp)
        exact le_antisymm (le_trans (le_max_left _ _) hle) hnn
      have htr0 : (Matrix.trace (M * Mᴴ)).re = 0 := by
        let U : Matrix (Fin d) (Fin d) ℂ := hMM.eigenvectorUnitary
        have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hMM.eigenvectorUnitary
        conv_lhs => rw [isHermitian_spectral_eq hMM]
        rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag, hall0]
      exact hM_ne (matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr0)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp only [opNorm, lt_self_iff_false, ↓reduceDIte]
    exact ⟨fun h => False.elim h, fun h => False.elim (h (Matrix.ext fun i => Fin.elim0 i))⟩

lemma opNorm_orthProj_mul_le_one {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    opNorm (P * Q) ≤ 1 := by
  by_cases hd : 0 < d
  · simp only [opNorm, hd, ↓reduceDIte]
    let W := P * Q
    let hWW : (W * Wᴴ).IsHermitian := (isPSD_mul_conjTranspose W).1
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hWW_eq : W * Wᴴ = P * Q * P := by
      dsimp [W]
      rw [conjTranspose_mul, hP.1.eq, hQ.1.eq]
      calc
        P * Q * (Q * P) = P * (Q * Q) * P := by simp [Matrix.mul_assoc]
        _ = P * Q * P := by rw [hQ.2]
    have h1Q : IsOrthProj (1 - Q) := by
      refine ⟨isHermitian_one.sub hQ.1, ?_⟩
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ.2]
      abel
    have h1P : IsOrthProj (1 - P) := by
      refine ⟨isHermitian_one.sub hP.1, ?_⟩
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.2]
      abel
    have h1_sub_psd : IsPSD (1 - W * Wᴴ) := by
      have hdecomp : (1 : Matrix (Fin d) (Fin d) ℂ) - W * Wᴴ =
          (1 - P) + P * (1 - Q) * Pᴴ := by
        rw [hWW_eq, hP.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP.2]
        abel
      rw [hdecomp]
      exact h1P.isPSD'.add (h1Q.isPSD'.conj P)
    have hev_le : ∀ i : Fin d, hWW.eigenvalues i ≤ 1 := by
      intro i
      let U : Matrix (Fin d) (Fin d) ℂ := hWW.eigenvectorUnitary
      have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hWW.eigenvectorUnitary
      let u : Fin d → ℂ := U *ᵥ Pi.single i 1
      have hUu : Uᴴ *ᵥ u = Pi.single i 1 := by
        dsimp [u]; rw [mulVec_mulVec, hU, one_mulVec]
      have hu_quad1 : (vecQuad 1 u).re = 1 := by
        rw [vecQuad_one_eq_normSqVec, ← innerVec_self_re, innerVec_mulVec, hUu, innerVec_self_re]
        simp [normSqVec, Finset.sum_eq_single i]
      have hu_quadW : (vecQuad (W * Wᴴ) u).re = hWW.eigenvalues i := by
        have hq : vecQuad (W * Wᴴ) u = (hWW.eigenvalues i : ℂ) := by
          conv_lhs => rw [isHermitian_spectral_eq hWW]
          rw [vecQuad_conj, hUu, vecQuad_stdBasis, diagonal_apply_eq]
        rw [hq, Complex.ofReal_re]
      have hnn := h1_sub_psd.2 u
      have hsub_q : (vecQuad (1 - W * Wᴴ) u).re =
          (vecQuad 1 u).re - (vecQuad (W * Wᴴ) u).re := by
        rw [vecQuad_sub, Complex.sub_re]
      rw [hsub_q, hu_quad1, hu_quadW] at hnn
      linarith
    have hsup_le : Finset.univ.sup' hne (fun i => max (hWW.eigenvalues i) 0) ≤ 1 := by
      refine Finset.sup'_le hne _ fun i _ => ?_
      exact max_le (hev_le i) (by norm_num)
    calc
      Real.sqrt (Finset.univ.sup' hne (fun i => max (hWW.eigenvalues i) 0))
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsup_le
      _ = 1 := Real.sqrt_one
  · simp [opNorm, hd]

lemma orthProj_mem_range_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (v : Fin d → ℂ) :
    v ∈ LinearMap.range P.toLin' ↔ P *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Matrix.toLin'_apply]
    rw [mulVec_mulVec, hP.2]
  · intro hv
    exact ⟨v, by simpa [Matrix.toLin'_apply] using hv⟩

/-- **Support Zero-Intersection Criterion (Vector Fixed-Point Form)**:
    for any two non-orthogonal orthogonal projections `P, Q` (`P * Q ≠ 0`),
    there is no nonzero vector fixed by both `P` and `Q` if and only if `opNorm (P * Q) < 1`. -/
theorem orthProj_zero_inter_vec_iff_opNorm_lt_one {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    (∀ v : Fin d → ℂ, P *ᵥ v = v → Q *ᵥ v = v → v = 0) ↔ opNorm (P * Q) < 1 := by
  by_cases hd : 0 < d
  · let W := P * Q
    let hWW : (W * Wᴴ).IsHermitian := (isPSD_mul_conjTranspose W).1
    have hWW_eq : W * Wᴴ = P * Q * P := by
      dsimp [W]
      rw [conjTranspose_mul, hP.1.eq, hQ.1.eq]
      calc
        P * Q * (Q * P) = P * (Q * Q) * P := by simp [Matrix.mul_assoc]
        _ = P * Q * P := by rw [hQ.2]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hle1 : opNorm W ≤ 1 := opNorm_orthProj_mul_le_one hP hQ
    constructor
    · intro hzero
      refine lt_of_le_of_ne hle1 ?_
      intro heq1
      simp only [opNorm, hd, ↓reduceDIte] at heq1
      have hnn_sup : 0 ≤ Finset.univ.sup' hne (fun i => max (hWW.eigenvalues i) 0) :=
        le_trans (le_max_right _ _)
          (Finset.le_sup' (fun k => max (hWW.eigenvalues k) 0) (Finset.mem_univ ⟨0, hd⟩))
      have hsup1 : Finset.univ.sup' hne (fun i => max (hWW.eigenvalues i) 0) = 1 := by
        have hsq := congrArg (fun t => t ^ 2) heq1
        rwa [Real.sq_sqrt hnn_sup, one_pow] at hsq
      rcases Finset.exists_mem_eq_sup' hne (fun i => max (hWW.eigenvalues i) 0) with ⟨i₀, _, hi₀⟩
      rw [hsup1] at hi₀
      have hev1 : hWW.eigenvalues i₀ = 1 := by
        rcases max_choice (hWW.eigenvalues i₀) 0 with hL | hR
        · rw [hL] at hi₀; exact hi₀.symm
        · rw [hR] at hi₀; norm_num at hi₀
      let U : Matrix (Fin d) (Fin d) ℂ := hWW.eigenvectorUnitary
      have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hWW.eigenvectorUnitary
      let u : Fin d → ℂ := U *ᵥ Pi.single i₀ 1
      have hUu : Uᴴ *ᵥ u = Pi.single i₀ 1 := by
        dsimp [u]; rw [mulVec_mulVec, hU, one_mulVec]
      have hu_norm : normSqVec u = 1 := by
        rw [← innerVec_self_re, innerVec_mulVec, hUu, innerVec_self_re]
        simp [normSqVec, Finset.sum_eq_single i₀]
      have hu_ne : u ≠ 0 := fun h0 => by
        rw [h0] at hu_norm
        simp [normSqVec] at hu_norm
      have hWWu : (W * Wᴴ) *ᵥ u = u := by
        have hdiag_e : Matrix.diagonal (fun k => (hWW.eigenvalues k : ℂ)) *ᵥ Pi.single i₀ 1 =
            Pi.single i₀ 1 := by
          ext k
          simp only [mulVec, dotProduct]
          rw [Finset.sum_eq_single i₀]
          · by_cases hk : k = i₀
            · subst hk; simp [hev1]
            · simp [diagonal_apply_ne _ hk, Pi.single_eq_of_ne hk]
          · intro j _ hji; simp [hji]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
        conv_lhs => rw [isHermitian_spectral_eq hWW]
        change (U * Matrix.diagonal (fun k => (hWW.eigenvalues k : ℂ)) * Uᴴ) *ᵥ u = u
        rw [← mulVec_mulVec, ← mulVec_mulVec, hUu, hdiag_e]
      have hPu : P *ᵥ u = u := by
        calc
          P *ᵥ u = P *ᵥ ((W * Wᴴ) *ᵥ u) := by rw [hWWu]
          _ = (P * (P * Q * P)) *ᵥ u := by rw [hWW_eq, mulVec_mulVec]
          _ = (P * Q * P) *ᵥ u := by
                have hp2 : P * (P * Q * P) = P * Q * P := by
                  calc
                    P * (P * Q * P) = (P * P) * Q * P := by simp [Matrix.mul_assoc]
                    _ = P * Q * P := by rw [hP.2]
                rw [hp2]
          _ = u := by rw [← hWW_eq, hWWu]
      have h1Qu_norm : normSqVec ((1 - Q) *ᵥ u) = 0 := by
        have h1Q_idem : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
          rw [(isHermitian_one.sub hQ.1).eq, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_sub, Matrix.mul_one, hQ.2]
          abel
        rw [← innerVec_self_re, innerVec_mulVec, mulVec_mulVec, h1Q_idem]
        have hsub : (1 - Q) *ᵥ u = u - Q *ᵥ u := by
          rw [sub_mulVec, one_mulVec]
        have hQu : innerVec (Q *ᵥ u) u = 1 := by
          have huQ : innerVec u (Q *ᵥ u) = 1 := by
            calc
              innerVec u (Q *ᵥ u) = innerVec (P *ᵥ u) (Q *ᵥ (P *ᵥ u)) := by rw [hPu]
              _ = innerVec u (P *ᵥ (Q *ᵥ (P *ᵥ u))) := by
                    have hm := innerVec_mulVec P u (Q *ᵥ (P *ᵥ u))
                    rw [hP.1.eq] at hm
                    exact hm.symm
              _ = innerVec u ((P * Q * P) *ᵥ u) := by
                    simp only [mulVec_mulVec, Matrix.mul_assoc]
              _ = innerVec u u := by rw [← hWW_eq, hWWu]
              _ = 1 := by rw [innerVec_self, hu_norm, Complex.ofReal_one]
          rw [← innerVec_conj_symm u (Q *ᵥ u), huQ, star_one]
        rw [hsub]
        have hnegL : ∀ x y : Fin d → ℂ, innerVec (-x) y = -innerVec x y := by
          intro x y; simpa using innerVec_smul_left (-1 : ℂ) x y
        rw [sub_eq_add_neg, innerVec_add_left, hnegL, innerVec_self, hu_norm, hQu]
        simp
      have h1Qu : (1 - Q) *ᵥ u = 0 := normSqVec_eq_zero_iff.mp h1Qu_norm
      have hQu : Q *ᵥ u = u := by
        rw [sub_mulVec, one_mulVec] at h1Qu
        exact (sub_eq_zero.mp h1Qu).symm
      exact hu_ne (hzero u hPu hQu)
    · intro hlt v hPv hQv
      by_contra hv_ne
      have hvn_pos : 0 < normSqVec v :=
        lt_of_le_of_ne (normSqVec_nonneg v) (Ne.symm (fun h => hv_ne (normSqVec_eq_zero_iff.mp h)))
      let c : ℝ := (Real.sqrt (normSqVec v))⁻¹
      let u : Fin d → ℂ := (c : ℂ) • v
      have hu_norm : normSqVec u = 1 := by
        rw [← innerVec_self_re]
        change (innerVec ((c : ℂ) • v) ((c : ℂ) • v)).re = 1
        rw [innerVec_smul_left, innerVec_smul_right, RCLike.star_def, Complex.conj_ofReal,
          innerVec_self, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        dsimp [c]
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hvn_pos), inv_mul_cancel₀ (ne_of_gt hvn_pos)]
      have hWWu : (W * Wᴴ) *ᵥ u = u := by
        rw [hWW_eq]
        dsimp [u]
        rw [mulVec_smul]
        congr 1
        have hstep : (P * Q * P) *ᵥ v = P *ᵥ (Q *ᵥ (P *ᵥ v)) := by
          simp [mulVec_mulVec, Matrix.mul_assoc]
        rw [hstep, hPv, hQv, hPv]
      let U : Matrix (Fin d) (Fin d) ℂ := hWW.eigenvectorUnitary
      have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hWW.eigenvectorUnitary
      have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hWW.eigenvectorUnitary
      let w : Fin d → ℂ := Uᴴ *ᵥ u
      have hw_norm : normSqVec w = 1 := by
        rw [← innerVec_self_re]
        dsimp [w]
        rw [innerVec_mulVec, conjTranspose_conjTranspose, mulVec_mulVec, hUU, one_mulVec,
          innerVec_self_re, hu_norm]
      have hquad1 : (vecQuad (W * Wᴴ) u).re = 1 := by
        unfold vecQuad
        rw [hWWu]
        change (innerVec u u).re = 1
        rw [innerVec_self_re, hu_norm]
      have hquad_le : (vecQuad (W * Wᴴ) u).re ≤
          Finset.univ.sup' hne (fun i => max (hWW.eigenvalues i) 0) := by
        have hq : (vecQuad (W * Wᴴ) u).re =
            ∑ i : Fin d, hWW.eigenvalues i * Complex.normSq (w i) := by
          conv_lhs => rw [isHermitian_spectral_eq hWW]
          rw [vecQuad_conj]
          change (innerVec w (Matrix.diagonal (fun i => (hWW.eigenvalues i : ℂ)) *ᵥ w)).re = _
          simp only [innerVec, dotProduct, mulVec, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [diagonal_apply_eq, ← mul_assoc]
            have hcomm : star (w i) * (hWW.eigenvalues i : ℂ) * w i =
                (hWW.eigenvalues i : ℂ) * (star (w i) * w i) := by ring
            rw [hcomm, conj_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
          · intro j _ hji; simp [diagonal_apply_ne _ (Ne.symm hji)]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
        rw [hq]
        calc
          ∑ i : Fin d, hWW.eigenvalues i * Complex.normSq (w i)
              ≤ ∑ i : Fin d, (Finset.univ.sup' hne (fun k => max (hWW.eigenvalues k) 0)) *
                  Complex.normSq (w i) := by
                refine Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right
                    (le_trans (le_max_left _ _)
                      (Finset.le_sup' (fun k => max (hWW.eigenvalues k) 0) (Finset.mem_univ i)))
                    (Complex.normSq_nonneg _)
          _ = (Finset.univ.sup' hne (fun k => max (hWW.eigenvalues k) 0)) * normSqVec w := by
                rw [← Finset.mul_sum]; rfl
          _ = Finset.univ.sup' hne (fun k => max (hWW.eigenvalues k) 0) := by
                rw [hw_norm, mul_one]
      rw [hquad1] at hquad_le
      have hge1 : 1 ≤ opNorm W := by
        simp only [opNorm, hd, ↓reduceDIte]
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (Finset.univ.sup' hne (fun i => max (hWW.eigenvalues i) 0)) :=
            Real.sqrt_le_sqrt hquad_le
      linarith
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp only [opNorm, lt_self_iff_false, ↓reduceDIte]
    exact ⟨fun _ => by norm_num, fun _ v _ _ => funext fun i => Fin.elim0 i⟩

/-- **Support Zero-Intersection Criterion (Submodule Range & Negative-Log Norm Form)**:
    for any two non-orthogonal orthogonal projections `PA, PB` (`PA * PB ≠ 0`),
    `range(PA) ∩ range(PB) = {0} ↔ ‖PA PB‖_op < 1 ↔ 0 < -2 log ‖PA PB‖_op`. -/
theorem orthProj_zero_intersection_iff {d : ℕ}
    {PA PB : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsOrthProj PA) (hB : IsOrthProj PB) (hne : PA * PB ≠ 0) :
    (LinearMap.range PA.toLin' ⊓ LinearMap.range PB.toLin' = ⊥ ↔ opNorm (PA * PB) < 1) ∧
    (opNorm (PA * PB) < 1 ↔ 0 < -2 * Real.log (opNorm (PA * PB))) := by
  have hop_pos : 0 < opNorm (PA * PB) := opNorm_pos_iff_ne_zero.mpr hne
  have hop_le : opNorm (PA * PB) ≤ 1 := opNorm_orthProj_mul_le_one hA hB
  refine ⟨?_, ?_⟩
  · rw [← orthProj_zero_inter_vec_iff_opNorm_lt_one hA hB]
    rw [Submodule.eq_bot_iff]
    constructor
    · intro hbot v hvA hvB
      exact hbot v ⟨(orthProj_mem_range_iff hA v).mpr hvA,
        (orthProj_mem_range_iff hB v).mpr hvB⟩
    · intro hvec v hv
      exact hvec v ((orthProj_mem_range_iff hA v).mp hv.1)
        ((orthProj_mem_range_iff hB v).mp hv.2)
  · constructor
    · intro hlt
      have hlog : Real.log (opNorm (PA * PB)) < 0 := by
        rw [← Real.log_one]
        exact Real.log_lt_log hop_pos hlt
      linarith
    · intro hpos
      have hlog : Real.log (opNorm (PA * PB)) < Real.log 1 := by
        rw [Real.log_one]
        linarith
      by_contra hge
      have heq1 : opNorm (PA * PB) = 1 := le_antisymm hop_le (not_lt.mp hge)
      rw [heq1] at hlog
      exact lt_irrefl _ hlog

/-! ## 2. Finite-Block Joint-Exponent Fidelity Optimization and Spectral Overlap Sandwich -/

/-- Dual spectral-truncation threshold feasibility for `(P, Q)` relative to `(A, B)` at scale `n`:
    `0 ≼ P ≼ e^{n x} A`, `0 ≼ Q ≼ e^{n y} B`, `Tr P ≤ 1`, `Tr Q ≤ 1`. -/
def JointExponentFeasible {D : ℕ} (n : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ)
    (x y : ℝ) (P Q : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  IsPSD P ∧ IsPSD Q ∧
  (P ≼ₗ ((Real.exp ((n : ℝ) * x) : ℝ) : ℂ) • A) ∧
  (Q ≼ₗ ((Real.exp ((n : ℝ) * y) : ℝ) : ℂ) • B) ∧
  (Matrix.trace P).re ≤ 1 ∧ (Matrix.trace Q).re ≤ 1

/-- Maximum quantum root fidelity `max F(P, Q)` over `JointExponentFeasible n A B x y`. -/
def blockMaxRootFidelity {D : ℕ} (n : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) (x y : ℝ) : ℝ :=
  sSup { f : ℝ | ∃ P Q, JointExponentFeasible n A B x y P Q ∧ f = rootFidelity P Q }

/-- Finite-block joint-exponent negative-log squared fidelity potential:
    `U_n(A, B; x, y) = -(1 / n) log(max F(P, Q)²) = -(2 / n) log(max F(P, Q))`. -/
def blockJointExponentPotential {D : ℕ} (n : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) (x y : ℝ) : ℝ :=
  -(2 / (n : ℝ)) * Real.log (blockMaxRootFidelity n A B x y)

/-- Single-copy two-parameter spectral log-moment of a PSD pair `(A, B)`:
    `-2 log ‖A^{u/2} B^{v/2}‖_{2/(u+v)}` for `u + v > 0`, and `-2 log ‖Π_A Π_B‖_op` at `(0, 0)`. -/
def pairLogMoment {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) (u v : ℝ) : ℝ :=
  if u + v ≤ 0 then
    -2 * Real.log (opNorm (supportProj A * supportProj B))
  else
    -2 * Real.log (schattenNorm (matPosRpow A (u / 2) * matPosRpow B (v / 2)) (2 / (u + v)))

lemma rootFidelity_le_sqrt_trace_mul {D : ℕ} {P Q : Matrix (Fin D) (Fin D) ℂ}
    (hP : IsPSD P) (hQ : IsPSD Q) :
    rootFidelity P Q ≤ Real.sqrt ((Matrix.trace P).re * (Matrix.trace Q).re) := by
  rcases exists_contraction_factors_rootFidelity hP hQ with ⟨R, S, hRP, hSQ, htr_eq⟩
  rw [← htr_eq]
  have htrR_le : (Matrix.trace (R * Rᴴ)).re ≤ (Matrix.trace P).re := by
    have hnn := hRP.trace_re_nonneg
    rw [trace_sub, Complex.sub_re] at hnn
    linarith
  have htrS_eq : (Matrix.trace (S * Sᴴ)).re = (Matrix.trace Q).re := by rw [hSQ]
  -- Frobenius Cauchy–Schwarz: `|(Tr(Rᴴ S)).re| ≤ √(Tr(R Rᴴ).re) * √(Tr(S Sᴴ).re)`
  have hcs : ((Matrix.trace (Rᴴ * S)).re) ^ 2 ≤
      (Matrix.trace (R * Rᴴ)).re * (Matrix.trace (S * Sᴴ)).re := by
    let e := finProdFinEquiv (m := D) (n := D)
    let vR : Fin (D * D) → ℂ := fun q => R (e.symm q).1 (e.symm q).2
    let vS : Fin (D * D) → ℂ := fun q => S (e.symm q).1 (e.symm q).2
    have hin : innerVec vR vS = Matrix.trace (Rᴴ * S) := by
      simp only [innerVec, dotProduct, Pi.star_apply, vR, vS]
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    have hnR : normSqVec vR = (Matrix.trace (R * Rᴴ)).re := by
      simp only [normSqVec, vR]
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        Complex.re_sum, self_mul_conj_eq_normSq, Complex.ofReal_re]
    have hnS : normSqVec vS = (Matrix.trace (S * Sᴴ)).re := by
      simp only [normSqVec, vS]
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        Complex.re_sum, self_mul_conj_eq_normSq, Complex.ofReal_re]
    have h1 := normSq_innerVec_le vR vS
    rw [hin, hnR, hnS] at h1
    have hre_le : ((Matrix.trace (Rᴴ * S)).re) ^ 2 ≤ Complex.normSq (Matrix.trace (Rᴴ * S)) := by
      rw [Complex.normSq_apply]
      have him : 0 ≤ (Matrix.trace (Rᴴ * S)).im * (Matrix.trace (Rᴴ * S)).im :=
        mul_self_nonneg _
      nlinarith
    exact le_trans hre_le h1
  have hnn_f : 0 ≤ (Matrix.trace (Rᴴ * S)).re := by
    rw [htr_eq]; exact rootFidelity_nonneg P Q
  have hprod_le : (Matrix.trace (R * Rᴴ)).re * (Matrix.trace (S * Sᴴ)).re ≤
      (Matrix.trace P).re * (Matrix.trace Q).re := by
    rw [htrS_eq]
    exact mul_le_mul_of_nonneg_right htrR_le hQ.trace_re_nonneg
  have hsq_rt := Real.sqrt_le_sqrt (le_trans hcs hprod_le)
  rwa [Real.sqrt_sq hnn_f] at hsq_rt

lemma jointExponentFeasible_zero {D : ℕ} (n : ℕ) {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (x y : ℝ) :
    JointExponentFeasible n A B x y 0 0 := by
  refine ⟨isPSD_zero D, isPSD_zero D, ?_, ?_, ?_, ?_⟩
  · unfold LoewnerLE; rw [sub_zero]; exact hA.smul_real (le_of_lt (Real.exp_pos _))
  · unfold LoewnerLE; rw [sub_zero]; exact hB.smul_real (le_of_lt (Real.exp_pos _))
  · simp
  · simp

lemma bddAbove_jointExponentFidelitySet {D : ℕ} (n : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) (x y : ℝ) :
    BddAbove { f : ℝ | ∃ P Q, JointExponentFeasible n A B x y P Q ∧ f = rootFidelity P Q } := by
  refine ⟨1, ?_⟩
  rintro f ⟨P, Q, hfeas, rfl⟩
  calc
    rootFidelity P Q ≤ Real.sqrt ((Matrix.trace P).re * (Matrix.trace Q).re) :=
      rootFidelity_le_sqrt_trace_mul hfeas.1 hfeas.2.1
    _ ≤ Real.sqrt (1 * 1) :=
      Real.sqrt_le_sqrt (mul_le_mul hfeas.2.2.2.2.1 hfeas.2.2.2.2.2
        hfeas.2.1.trace_re_nonneg (by norm_num))
    _ = 1 := by simp

lemma le_blockMaxRootFidelity {D : ℕ} {n : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    {x y : ℝ} {P Q : Matrix (Fin D) (Fin D) ℂ}
    (hfeas : JointExponentFeasible n A B x y P Q) :
    rootFidelity P Q ≤ blockMaxRootFidelity n A B x y :=
  le_csSup (bddAbove_jointExponentFidelitySet n A B x y) ⟨P, Q, hfeas, rfl⟩

lemma blockMaxRootFidelity_le_of_forall {D : ℕ} {n : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) {x y M : ℝ}
    (hM : ∀ P Q, JointExponentFeasible n A B x y P Q → rootFidelity P Q ≤ M) :
    blockMaxRootFidelity n A B x y ≤ M := by
  refine csSup_le ⟨rootFidelity 0 0, 0, 0, jointExponentFeasible_zero n hA hB x y, rfl⟩ ?_
  rintro f ⟨P, Q, hfeas, rfl⟩
  exact hM P Q hfeas

lemma blockMaxRootFidelity_le_one {D : ℕ} (n : ℕ) {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (x y : ℝ) :
    blockMaxRootFidelity n A B x y ≤ 1 := by
  refine blockMaxRootFidelity_le_of_forall hA hB fun P Q hfeas => ?_
  calc
    rootFidelity P Q ≤ Real.sqrt ((Matrix.trace P).re * (Matrix.trace Q).re) :=
      rootFidelity_le_sqrt_trace_mul hfeas.1 hfeas.2.1
    _ ≤ Real.sqrt (1 * 1) :=
      Real.sqrt_le_sqrt (mul_le_mul hfeas.2.2.2.2.1 hfeas.2.2.2.2.2
        hfeas.2.1.trace_re_nonneg (by norm_num))
    _ = 1 := by simp

/-- Invariance of `blockMaxRootFidelity` and `blockJointExponentPotential` under any CPTP
    compression/recovery pair `(𝒞, ℛ)` that recovers `A` and `B` losslessly. -/
lemma blockMaxRootFidelity_le_of_cptp {D₁ D₂ : ℕ} (Φ : CPTPMap D₁ D₂)
    (n : ℕ) {A B : Matrix (Fin D₁) (Fin D₁) ℂ} (hA : IsPSD A) (hB : IsPSD B) (x y : ℝ) :
    blockMaxRootFidelity n A B x y ≤
      blockMaxRootFidelity n (Φ.apply A) (Φ.apply B) x y := by
  refine blockMaxRootFidelity_le_of_forall hA hB fun P Q hfeas => ?_
  have hfeas' : JointExponentFeasible n (Φ.apply A) (Φ.apply B) x y (Φ.apply P) (Φ.apply Q) := by
    refine ⟨Φ.map_psd hfeas.1, Φ.map_psd hfeas.2.1, ?_, ?_, ?_, ?_⟩
    · have h1 := Φ.map_loewner hfeas.2.2.1
      rwa [Φ.apply_smul] at h1
    · have h2 := Φ.map_loewner hfeas.2.2.2.1
      rwa [Φ.apply_smul] at h2
    · rw [Φ.map_trace]; exact hfeas.2.2.2.2.1
    · rw [Φ.map_trace]; exact hfeas.2.2.2.2.2
  exact le_trans (Φ.rootFidelity_le_apply hfeas.1 hfeas.2.1) (le_blockMaxRootFidelity hfeas')

lemma blockMaxRootFidelity_eq_of_round_trip {D₁ D₂ : ℕ}
    (𝒞 : CPTPMap D₁ D₂) (ℛ : CPTPMap D₂ D₁)
    (n : ℕ) {A B : Matrix (Fin D₁) (Fin D₁) ℂ} (hA : IsPSD A) (hB : IsPSD B)
    (hRA : ℛ.apply (𝒞.apply A) = A) (hRB : ℛ.apply (𝒞.apply B) = B) (x y : ℝ) :
    blockMaxRootFidelity n (𝒞.apply A) (𝒞.apply B) x y =
      blockMaxRootFidelity n A B x y := by
  apply le_antisymm
  · have h := blockMaxRootFidelity_le_of_cptp ℛ n (𝒞.map_psd hA) (𝒞.map_psd hB) x y
    rwa [hRA, hRB] at h
  · exact blockMaxRootFidelity_le_of_cptp 𝒞 n hA hB x y

lemma blockJointExponentPotential_eq_of_round_trip {D₁ D₂ : ℕ}
    (𝒞 : CPTPMap D₁ D₂) (ℛ : CPTPMap D₂ D₁)
    (n : ℕ) {A B : Matrix (Fin D₁) (Fin D₁) ℂ} (hA : IsPSD A) (hB : IsPSD B)
    (hRA : ℛ.apply (𝒞.apply A) = A) (hRB : ℛ.apply (𝒞.apply B) = B) (x y : ℝ) :
    blockJointExponentPotential n (𝒞.apply A) (𝒞.apply B) x y =
      blockJointExponentPotential n A B x y := by
  simp only [blockJointExponentPotential,
    blockMaxRootFidelity_eq_of_round_trip 𝒞 ℛ n hA hB hRA hRB x y]

/-- Explicit eigenbasis spectral overlap data for a pair of non-orthogonal density matrices
    `(A, B)` on `ℂ^D` at normalization scale `n ≥ 1`. -/
structure SpectralOverlapData (D n : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) where
  posSpecA : Finset (Fin D)
  posSpecB : Finset (Fin D)
  basisA : Fin D → (Fin D → ℂ)
  basisB : Fin D → (Fin D → ℂ)
  weightLogA : Fin D → ℝ
  weightLogB : Fin D → ℝ
  posOverlapSet : Finset (Fin D × Fin D)
  posOverlap_nonempty : posOverlapSet.Nonempty
  posOverlap_subset : posOverlapSet ⊆ posSpecA ×ˢ posSpecB
  overlapLog : Fin D → Fin D → ℝ
  weightLogA_nonneg : ∀ i ∈ posSpecA, 0 ≤ weightLogA i
  weightLogB_nonneg : ∀ j ∈ posSpecB, 0 ≤ weightLogB j
  weightLogA_sum_exp : ∑ i ∈ posSpecA, Real.exp (-(n : ℝ) * weightLogA i) = 1
  weightLogB_sum_exp : ∑ j ∈ posSpecB, Real.exp (-(n : ℝ) * weightLogB j) = 1
  overlapLog_nonneg : ∀ ij ∈ posOverlapSet, 0 ≤ overlapLog ij.1 ij.2
  overlapLog_spec : ∀ ij ∈ posOverlapSet,
    Complex.normSq (innerVec (basisA ij.1) (basisB ij.2)) =
      Real.exp (-(n : ℝ) * overlapLog ij.1 ij.2)

/-- Discrete joint-exponent lower envelope
    `L_n(x, y) = min_{(i, j) ∈ 𝒪} {z_{i j} + (x_i - x)_+ + (y_j - y)_+}`. -/
def SpectralOverlapData.discreteEnvelope {D n : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (S : SpectralOverlapData D n A B) (x y : ℝ) : ℝ :=
  S.posOverlapSet.inf' S.posOverlap_nonempty fun ij =>
    S.overlapLog ij.1 ij.2 + max (S.weightLogA ij.1 - x) 0 + max (S.weightLogB ij.2 - y) 0

/-- Discrete spectral log-moment minimum
    `min_{(i, j) ∈ 𝒪} {z_{i j} + u x_i + v y_j}`. -/
def SpectralOverlapData.discreteMomentMin {D n : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (S : SpectralOverlapData D n A B) (u v : ℝ) : ℝ :=
  S.posOverlapSet.inf' S.posOverlap_nonempty fun ij =>
    S.overlapLog ij.1 ij.2 + u * S.weightLogA ij.1 + v * S.weightLogB ij.2

/-- Exact Legendre–Fenchel transform of the discrete envelope `L_n(x, y)` on `[0, ∞)²`:
    for all `0 ≤ u, v ≤ 1`, `inf_{x, y ≥ 0} {L_n(x, y) + u x + v y} = min_{(i,j) ∈ 𝒪} {z_{ij} + u x_i + v y_j}`. -/
theorem SpectralOverlapData.discreteEnvelope_legendre_inf
    {D n : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (S : SpectralOverlapData D n A B) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    sInf { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0, val = S.discreteEnvelope x y + u * x + v * y } =
      S.discreteMomentMin u v := by
  have hpoint : ∀ x ≥ 0, ∀ y ≥ 0, S.discreteMomentMin u v ≤ S.discreteEnvelope x y + u * x + v * y := by
    intro x hx y hy
    rcases Finset.exists_mem_eq_inf' S.posOverlap_nonempty
      (fun ij => S.overlapLog ij.1 ij.2 + max (S.weightLogA ij.1 - x) 0 +
        max (S.weightLogB ij.2 - y) 0) with ⟨ij, hij, heq⟩
    unfold SpectralOverlapData.discreteEnvelope
    rw [heq]
    have h1 : u * S.weightLogA ij.1 ≤ max (S.weightLogA ij.1 - x) 0 + u * x := by
      by_cases hle : x ≤ S.weightLogA ij.1
      · have hm : S.weightLogA ij.1 - x ≤ max (S.weightLogA ij.1 - x) 0 := le_max_left _ _
        have hu_diff : 0 ≤ (1 - u) * (S.weightLogA ij.1 - x) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have hm : 0 ≤ max (S.weightLogA ij.1 - x) 0 := le_max_right _ _
        have hu_diff : u * S.weightLogA ij.1 ≤ u * x :=
          mul_le_mul_of_nonneg_left (le_of_not_ge hle) hu0
        linarith
    have h2 : v * S.weightLogB ij.2 ≤ max (S.weightLogB ij.2 - y) 0 + v * y := by
      by_cases hle : y ≤ S.weightLogB ij.2
      · have hm : S.weightLogB ij.2 - y ≤ max (S.weightLogB ij.2 - y) 0 := le_max_left _ _
        have hv_diff : 0 ≤ (1 - v) * (S.weightLogB ij.2 - y) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have hm : 0 ≤ max (S.weightLogB ij.2 - y) 0 := le_max_right _ _
        have hv_diff : v * S.weightLogB ij.2 ≤ v * y :=
          mul_le_mul_of_nonneg_left (le_of_not_ge hle) hv0
        linarith
    have hmin_le : S.discreteMomentMin u v ≤
        S.overlapLog ij.1 ij.2 + u * S.weightLogA ij.1 + v * S.weightLogB ij.2 :=
      Finset.inf'_le _ hij
    linarith
  apply le_antisymm
  · rcases Finset.exists_mem_eq_inf' S.posOverlap_nonempty
      (fun ij => S.overlapLog ij.1 ij.2 + u * S.weightLogA ij.1 + v * S.weightLogB ij.2) with
      ⟨ij₀, hij₀, hmin_eq⟩
    unfold SpectralOverlapData.discreteMomentMin
    rw [hmin_eq]
    have hmem_prod := S.posOverlap_subset hij₀
    rcases Finset.mem_product.mp hmem_prod with ⟨hi₀, hj₀⟩
    let x₀ := S.weightLogA ij₀.1
    let y₀ := S.weightLogB ij₀.2
    have hx₀ : 0 ≤ x₀ := S.weightLogA_nonneg ij₀.1 hi₀
    have hy₀ : 0 ≤ y₀ := S.weightLogB_nonneg ij₀.2 hj₀
    have hb : BddBelow { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0,
        val = S.discreteEnvelope x y + u * x + v * y } := by
      refine ⟨S.discreteMomentMin u v, ?_⟩
      rintro val ⟨x, hx, y, hy, rfl⟩
      exact hpoint x hx y hy
    refine le_trans (csInf_le hb ⟨x₀, hx₀, y₀, hy₀, rfl⟩) ?_
    have henv_le : S.discreteEnvelope x₀ y₀ ≤ S.overlapLog ij₀.1 ij₀.2 := by
      have h := Finset.inf'_le
        (fun ij => S.overlapLog ij.1 ij.2 + max (S.weightLogA ij.1 - x₀) 0 +
          max (S.weightLogB ij.2 - y₀) 0) hij₀
      have hmx : max (S.weightLogA ij₀.1 - x₀) 0 = 0 := by
        dsimp [x₀]; rw [sub_self, max_self]
      have hmy : max (S.weightLogB ij₀.2 - y₀) 0 = 0 := by
        dsimp [y₀]; rw [sub_self, max_self]
      change S.discreteEnvelope x₀ y₀ ≤
        S.overlapLog ij₀.1 ij₀.2 + max (S.weightLogA ij₀.1 - x₀) 0 +
          max (S.weightLogB ij₀.2 - y₀) 0 at h
      rwa [hmx, hmy, add_zero, add_zero] at h
    dsimp [x₀, y₀] at henv_le ⊢
    linarith
  · refine le_csInf ⟨S.discreteEnvelope 0 0 + u * 0 + v * 0, 0, le_refl 0, 0, le_refl 0, rfl⟩ ?_
    rintro val ⟨x, hx, y, hy, rfl⟩
    exact hpoint x hx y hy

/-- Helper: decompose a Hermitian matrix `H = U * diag(α) * Uᴴ` as `∑ i, α_i • |u_i⟩⟨u_i|`. -/
lemma unitary_diag_eq_sum_rankOneProj {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (α : Fin D → ℂ) :
    U * Matrix.diagonal α * Uᴴ =
      ∑ k : Fin D, α k • rankOneProj (U *ᵥ Pi.single k 1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rankOneProj, outerMat, Matrix.of_apply, conjTranspose_apply, mulVec, dotProduct]
  have hcol : ∀ (a : Fin D) (k : Fin D),
      (∑ x : Fin D, U a x * (Pi.single k 1 : Fin D → ℂ) x) = U a k := by
    intro a k
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
    · intro hk0; exact False.elim (hk0 (Finset.mem_univ k))
  simp_rw [hcol]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [diagonal_apply_eq]; ring
  · intro l _ hlk; simp [diagonal_apply_ne _ hlk]
  · intro hk0; exact False.elim (hk0 (Finset.mem_univ k))

lemma unitary_sum_rankOneProj_eq_one {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hUU : U * Uᴴ = 1) :
    (∑ k : Fin D, rankOneProj (U *ᵥ Pi.single k 1)) = 1 := by
  have h := unitary_diag_eq_sum_rankOneProj U (fun _ : Fin D => (1 : ℂ))
  simp only [diagonal_one, Matrix.mul_one, one_smul] at h
  rw [← h, hUU]

/-- Canonical construction of `SpectralOverlapData D n A B` together with **Equations (2) & (3)**
    (the finite-block joint-exponent fidelity sandwich and the spectral log-moment sandwich)
    for ANY pair of non-orthogonal density matrices `(A, B)` on `ℂ^D` (`n ≥ 1`). -/
theorem exists_spectralOverlapData_and_sandwiches {D n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (hnonorth : 0 < (Matrix.trace (A * B)).re) :
    ∃ S : SpectralOverlapData D n A B,
      (∀ x y : ℝ,
        S.discreteEnvelope x y - 4 * Real.log (D : ℝ) / (n : ℝ) ≤
          blockJointExponentPotential n A B x y ∧
        blockJointExponentPotential n A B x y ≤ S.discreteEnvelope x y) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        0 ≤ S.discreteMomentMin u v - (1 / (n : ℝ)) * pairLogMoment A B u v ∧
        S.discreteMomentMin u v - (1 / (n : ℝ)) * pairLogMoment A B u v ≤
          4 * Real.log (D : ℝ) / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hD_pos : 0 < D := by
    by_contra hd0
    have h0 : D = 0 := Nat.eq_zero_of_not_pos hd0
    subst h0
    have hA0 : A = 0 := Matrix.ext fun i => Fin.elim0 i
    have htr := hA.2
    rw [hA0, trace_zero] at htr
    exact zero_ne_one htr
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le zero_lt_one hD_ge1
  let hAH := hA.1.1
  let hBH := hB.1.1
  let UA : Matrix (Fin D) (Fin D) ℂ := hAH.eigenvectorUnitary
  let UB : Matrix (Fin D) (Fin D) ℂ := hBH.eigenvectorUnitary
  have hUA : UAᴴ * UA = 1 := unitary_conjTranspose_mul hAH.eigenvectorUnitary
  have hUAA : UA * UAᴴ = 1 := unitary_mul_conjTranspose hAH.eigenvectorUnitary
  have hUB : UBᴴ * UB = 1 := unitary_conjTranspose_mul hBH.eigenvectorUnitary
  have hUBB : UB * UBᴴ = 1 := unitary_mul_conjTranspose hBH.eigenvectorUnitary
  let α : Fin D → ℝ := hAH.eigenvalues
  let β : Fin D → ℝ := hBH.eigenvalues
  have hα_nn : ∀ i, 0 ≤ α i := fun i => hA.1.eigenvalues_nonneg i
  have hβ_nn : ∀ j, 0 ≤ β j := fun j => hB.1.eigenvalues_nonneg j
  have hα_sum : ∑ i : Fin D, α i = 1 := by
    have htr := congrArg Complex.re hA.2
    conv_lhs at htr => rw [isHermitian_spectral_eq hAH]
    rw [Matrix.trace_mul_cycle UA _ UAᴴ, hUA, Matrix.one_mul] at htr
    simpa [Matrix.trace, Matrix.diag] using htr
  have hβ_sum : ∑ j : Fin D, β j = 1 := by
    have htr := congrArg Complex.re hB.2
    conv_lhs at htr => rw [isHermitian_spectral_eq hBH]
    rw [Matrix.trace_mul_cycle UB _ UBᴴ, hUB, Matrix.one_mul] at htr
    simpa [Matrix.trace, Matrix.diag] using htr
  have hα_le1 : ∀ i, α i ≤ 1 := fun i => by
    rw [← hα_sum]
    exact Finset.single_le_sum (fun k _ => hα_nn k) (Finset.mem_univ i)
  have hβ_le1 : ∀ j, β j ≤ 1 := fun j => by
    rw [← hβ_sum]
    exact Finset.single_le_sum (fun k _ => hβ_nn k) (Finset.mem_univ j)
  let a : Fin D → (Fin D → ℂ) := fun i => UA *ᵥ Pi.single i 1
  let b : Fin D → (Fin D → ℂ) := fun j => UB *ᵥ Pi.single j 1
  have ha_norm : ∀ i, normSqVec (a i) = 1 := by
    intro i
    rw [← innerVec_self_re]
    dsimp [a]
    rw [innerVec_mulVec, mulVec_mulVec, hUA, one_mulVec, innerVec_self_re]
    simp [normSqVec, Finset.sum_eq_single i]
  have hb_norm : ∀ j, normSqVec (b j) = 1 := by
    intro j
    rw [← innerVec_self_re]
    dsimp [b]
    rw [innerVec_mulVec, mulVec_mulVec, hUB, one_mulVec, innerVec_self_re]
    simp [normSqVec, Finset.sum_eq_single j]
  have hA_decomp : A = ∑ i : Fin D, (α i : ℂ) • rankOneProj (a i) := by
    conv_lhs => rw [isHermitian_spectral_eq hAH]
    exact unitary_diag_eq_sum_rankOneProj UA (fun i => (α i : ℂ))
  have hB_decomp : B = ∑ j : Fin D, (β j : ℂ) • rankOneProj (b j) := by
    conv_lhs => rw [isHermitian_spectral_eq hBH]
    exact unitary_diag_eq_sum_rankOneProj UB (fun j => (β j : ℂ))
  let I : Finset (Fin D) := Finset.univ.filter (fun i => 0 < α i)
  let J : Finset (Fin D) := Finset.univ.filter (fun j => 0 < β j)
  let x_wt : Fin D → ℝ := fun i => -(1 / (n : ℝ)) * Real.log (α i)
  let y_wt : Fin D → ℝ := fun j => -(1 / (n : ℝ)) * Real.log (β j)
  let 𝒪 : Finset (Fin D × Fin D) :=
    (I ×ˢ J).filter (fun ij => 0 < Complex.normSq (innerVec (a ij.1) (b ij.2)))
  let z_ov : Fin D → Fin D → ℝ :=
    fun i j => -(1 / (n : ℝ)) * Real.log (Complex.normSq (innerVec (a i) (b j)))
  -- Prove `Tr(A * B).re = ∑ i, ∑ j, α i * β j * |⟨a_i, b_j⟩|²`, hence `𝒪.Nonempty`!
  have htrAB_expand : (Matrix.trace (A * B)).re =
      ∑ i : Fin D, ∑ j : Fin D, α i * β j * Complex.normSq (innerVec (a i) (b j)) := by
    conv_lhs => rw [hA_decomp, hB_decomp]
    rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul]
    unfold rankOneProj
    rw [outerMat_mul_outerMat, trace_smul, trace_outerMat, smul_eq_mul, smul_eq_mul]
    rw [← innerVec_conj_symm (a i) (b j), self_mul_conj_eq_normSq]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h𝒪_ne : 𝒪.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : (∑ i : Fin D, ∑ j : Fin D, α i * β j * Complex.normSq (innerVec (a i) (b j))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : 0 < α i
      · by_cases hj : 0 < β j
        · by_cases hov : 0 < Complex.normSq (innerVec (a i) (b j))
          · have hmem : (i, j) ∈ 𝒪 := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, hov⟩
            rw [hemp] at hmem
            exact False.elim (Finset.notMem_empty _ hmem)
          · have h0 : Complex.normSq (innerVec (a i) (b j)) = 0 :=
              le_antisymm (not_lt.mp hov) (Complex.normSq_nonneg _)
            rw [h0, mul_zero]
        · have h0 : β j = 0 := le_antisymm (not_lt.mp hj) (hβ_nn j)
          rw [h0, mul_zero, zero_mul]
      · have h0 : α i = 0 := le_antisymm (not_lt.mp hi) (hα_nn i)
        rw [h0, zero_mul, zero_mul]
    rw [htrAB_expand, hz] at hnonorth
    linarith
  have hx_nn : ∀ i ∈ I, 0 ≤ x_wt i := by
    intro i hi
    have hpos : 0 < α i := (Finset.mem_filter.mp hi).2
    have hlog : Real.log (α i) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log hpos (hα_le1 i)
    dsimp [x_wt]
    have h1n : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (le_of_lt hn_pos)
    nlinarith
  have hy_nn : ∀ j ∈ J, 0 ≤ y_wt j := by
    intro j hj
    have hpos : 0 < β j := (Finset.mem_filter.mp hj).2
    have hlog : Real.log (β j) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log hpos (hβ_le1 j)
    dsimp [y_wt]
    have h1n : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (le_of_lt hn_pos)
    nlinarith
  have hx_exp : ∀ i ∈ I, Real.exp (-(n : ℝ) * x_wt i) = α i := by
    intro i hi
    have hpos : 0 < α i := (Finset.mem_filter.mp hi).2
    have halg : -(n : ℝ) * x_wt i = Real.log (α i) := by
      dsimp [x_wt]; field_simp [hn_ne]
    rw [halg, Real.exp_log hpos]
  have hy_exp : ∀ j ∈ J, Real.exp (-(n : ℝ) * y_wt j) = β j := by
    intro j hj
    have hpos : 0 < β j := (Finset.mem_filter.mp hj).2
    have halg : -(n : ℝ) * y_wt j = Real.log (β j) := by
      dsimp [y_wt]; field_simp [hn_ne]
    rw [halg, Real.exp_log hpos]
  have hx_sum : ∑ i ∈ I, Real.exp (-(n : ℝ) * x_wt i) = 1 := by
    rw [Finset.sum_congr rfl hx_exp]
    rw [← hα_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
    have hnp : ¬ 0 < α i := fun h => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact le_antisymm (not_lt.mp hnp) (hα_nn i)
  have hy_sum : ∑ j ∈ J, Real.exp (-(n : ℝ) * y_wt j) = 1 := by
    rw [Finset.sum_congr rfl hy_exp]
    rw [← hβ_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
    have hnp : ¬ 0 < β j := fun h => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact le_antisymm (not_lt.mp hnp) (hβ_nn j)
  have hz_nn : ∀ ij ∈ 𝒪, 0 ≤ z_ov ij.1 ij.2 := by
    intro ij hij
    have hov_pos : 0 < Complex.normSq (innerVec (a ij.1) (b ij.2)) :=
      (Finset.mem_filter.mp hij).2
    have hov_le1 : Complex.normSq (innerVec (a ij.1) (b ij.2)) ≤ 1 := by
      calc
        Complex.normSq (innerVec (a ij.1) (b ij.2))
            ≤ normSqVec (a ij.1) * normSqVec (b ij.2) := normSq_innerVec_le _ _
        _ = 1 := by rw [ha_norm, hb_norm, mul_one]
    have hlog : Real.log (Complex.normSq (innerVec (a ij.1) (b ij.2))) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log hov_pos hov_le1
    dsimp [z_ov]
    have h1n : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (le_of_lt hn_pos)
    nlinarith
  have hz_exp : ∀ ij ∈ 𝒪,
      Complex.normSq (innerVec (a ij.1) (b ij.2)) = Real.exp (-(n : ℝ) * z_ov ij.1 ij.2) := by
    intro ij hij
    have hov_pos : 0 < Complex.normSq (innerVec (a ij.1) (b ij.2)) :=
      (Finset.mem_filter.mp hij).2
    have halg : -(n : ℝ) * z_ov ij.1 ij.2 =
        Real.log (Complex.normSq (innerVec (a ij.1) (b ij.2))) := by
      dsimp [z_ov]; field_simp [hn_ne]
    rw [halg, Real.exp_log hov_pos]
  have hz_norm_exp : ∀ ij ∈ 𝒪,
      ‖innerVec (a ij.1) (b ij.2)‖ = Real.exp (-((n : ℝ) / 2) * z_ov ij.1 ij.2) := by
    intro ij hij
    have hsq := hz_exp ij hij
    rw [← Complex.sq_norm] at hsq
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hrt
    have hexp_half : Real.sqrt (Real.exp (-(n : ℝ) * z_ov ij.1 ij.2)) =
        Real.exp (-((n : ℝ) / 2) * z_ov ij.1 ij.2) := by
      have h2 : (Real.exp (-((n : ℝ) / 2) * z_ov ij.1 ij.2)) ^ 2 =
          Real.exp (-(n : ℝ) * z_ov ij.1 ij.2) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      rw [← h2, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    rwa [hexp_half] at hrt
  let S : SpectralOverlapData D n A B :=
    { posSpecA := I
      posSpecB := J
      basisA := a
      basisB := b
      weightLogA := x_wt
      weightLogB := y_wt
      posOverlapSet := 𝒪
      posOverlap_nonempty := h𝒪_ne
      posOverlap_subset := Finset.filter_subset _ _
      overlapLog := z_ov
      weightLogA_nonneg := hx_nn
      weightLogB_nonneg := hy_nn
      weightLogA_sum_exp := hx_sum
      weightLogB_sum_exp := hy_sum
      overlapLog_nonneg := hz_nn
      overlapLog_spec := hz_exp }
  refine ⟨S, ?_, ?_⟩
  -- PART A: Proof of Equation (2) (Joint-Exponent Sandwich)
  · intro x y
    -- A1: Lower bound on `blockMaxRootFidelity`: `exp(-(n/2) L_n(x, y)) ≤ blockMaxRootFidelity`
    rcases Finset.exists_mem_eq_inf' S.posOverlap_nonempty
      (fun ij => S.overlapLog ij.1 ij.2 + max (S.weightLogA ij.1 - x) 0 +
        max (S.weightLogB ij.2 - y) 0) with ⟨ij₀, hij₀, hLn_eq⟩
    have hmem_prod := S.posOverlap_subset hij₀
    rcases Finset.mem_product.mp hmem_prod with ⟨hi₀, hj₀⟩
    let i₀ := ij₀.1
    let j₀ := ij₀.2
    let c₁ : ℝ := Real.exp (-(n : ℝ) * max (x_wt i₀ - x) 0)
    let c₂ : ℝ := Real.exp (-(n : ℝ) * max (y_wt j₀ - y) 0)
    have hc₁_pos : 0 < c₁ := Real.exp_pos _
    have hc₂_pos : 0 < c₂ := Real.exp_pos _
    have hc₁_le1 : c₁ ≤ 1 := by
      dsimp [c₁]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have hm : 0 ≤ max (x_wt i₀ - x) 0 := le_max_right _ _
        nlinarith)
    have hc₂_le1 : c₂ ≤ 1 := by
      dsimp [c₂]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have hm : 0 ≤ max (y_wt j₀ - y) 0 := le_max_right _ _
        nlinarith)
    have hc₁_exponent : c₁ ≤ Real.exp ((n : ℝ) * x) * α i₀ := by
      rw [← hx_exp i₀ hi₀, ← Real.exp_add]
      dsimp [c₁]
      refine Real.exp_le_exp.mpr ?_
      have hm : x_wt i₀ - x ≤ max (x_wt i₀ - x) 0 := le_max_left _ _
      nlinarith
    have hc₂_exponent : c₂ ≤ Real.exp ((n : ℝ) * y) * β j₀ := by
      rw [← hy_exp j₀ hj₀, ← Real.exp_add]
      dsimp [c₂]
      refine Real.exp_le_exp.mpr ?_
      have hm : y_wt j₀ - y ≤ max (y_wt j₀ - y) 0 := le_max_left _ _
      nlinarith
    let P₀ : Matrix (Fin D) (Fin D) ℂ := (c₁ : ℂ) • rankOneProj (a i₀)
    let Q₀ : Matrix (Fin D) (Fin D) ℂ := (c₂ : ℂ) • rankOneProj (b j₀)
    have hP₀_psd : IsPSD P₀ := (isPSD_rankOneProj (a i₀)).smul_real (le_of_lt hc₁_pos)
    have hQ₀_psd : IsPSD Q₀ := (isPSD_rankOneProj (b j₀)).smul_real (le_of_lt hc₂_pos)
    have hfeas₀ : JointExponentFeasible n A B x y P₀ Q₀ := by
      refine ⟨hP₀_psd, hQ₀_psd, ?_, ?_, ?_, ?_⟩
      · -- `P₀ ≼ₗ exp(n x) A`
        have hsingle_le : (α i₀ : ℂ) • rankOneProj (a i₀) ≼ₗ A := by
          rw [hA_decomp]
          unfold LoewnerLE
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), add_sub_cancel_right]
          have hsum_psd : ∀ (T : Finset (Fin D)),
              IsPSD (∑ k ∈ T, (α k : ℂ) • rankOneProj (a k)) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simpa using isPSD_zero D
            | @insert k T hk ih =>
              rw [Finset.sum_insert hk]
              exact ((isPSD_rankOneProj (a k)).smul_real (hα_nn k)).add ih
          exact hsum_psd (Finset.univ.erase i₀)
        have hstep1 : P₀ ≼ₗ ((Real.exp ((n : ℝ) * x) * α i₀ : ℝ) : ℂ) • rankOneProj (a i₀) := by
          unfold LoewnerLE
          change IsPSD (((Real.exp ((n : ℝ) * x) * α i₀ : ℝ) : ℂ) • rankOneProj (a i₀) -
            (c₁ : ℂ) • rankOneProj (a i₀))
          rw [← sub_smul, ← Complex.ofReal_sub]
          exact (isPSD_rankOneProj (a i₀)).smul_real (sub_nonneg.mpr hc₁_exponent)
        have hstep2 : ((Real.exp ((n : ℝ) * x) * α i₀ : ℝ) : ℂ) • rankOneProj (a i₀) ≼ₗ
            ((Real.exp ((n : ℝ) * x) : ℝ) : ℂ) • A := by
          rw [Complex.ofReal_mul, ← smul_smul]
          unfold LoewnerLE
          rw [← smul_sub]
          exact hsingle_le.smul_real (le_of_lt (Real.exp_pos _))
        exact hstep1.trans hstep2
      · -- `Q₀ ≼ₗ exp(n y) B`
        have hsingle_le : (β j₀ : ℂ) • rankOneProj (b j₀) ≼ₗ B := by
          rw [hB_decomp]
          unfold LoewnerLE
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), add_sub_cancel_right]
          have hsum_psd : ∀ (T : Finset (Fin D)),
              IsPSD (∑ k ∈ T, (β k : ℂ) • rankOneProj (b k)) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simpa using isPSD_zero D
            | @insert k T hk ih =>
              rw [Finset.sum_insert hk]
              exact ((isPSD_rankOneProj (b k)).smul_real (hβ_nn k)).add ih
          exact hsum_psd (Finset.univ.erase j₀)
        have hstep1 : Q₀ ≼ₗ ((Real.exp ((n : ℝ) * y) * β j₀ : ℝ) : ℂ) • rankOneProj (b j₀) := by
          unfold LoewnerLE
          change IsPSD (((Real.exp ((n : ℝ) * y) * β j₀ : ℝ) : ℂ) • rankOneProj (b j₀) -
            (c₂ : ℂ) • rankOneProj (b j₀))
          rw [← sub_smul, ← Complex.ofReal_sub]
          exact (isPSD_rankOneProj (b j₀)).smul_real (sub_nonneg.mpr hc₂_exponent)
        have hstep2 : ((Real.exp ((n : ℝ) * y) * β j₀ : ℝ) : ℂ) • rankOneProj (b j₀) ≼ₗ
            ((Real.exp ((n : ℝ) * y) : ℝ) : ℂ) • B := by
          rw [Complex.ofReal_mul, ← smul_smul]
          unfold LoewnerLE
          rw [← smul_sub]
          exact hsingle_le.smul_real (le_of_lt (Real.exp_pos _))
        exact hstep1.trans hstep2
      · change (Matrix.trace ((c₁ : ℂ) • rankOneProj (a i₀))).re ≤ 1
        rw [trace_smul, trace_rankOneProj, ha_norm i₀, smul_eq_mul, Complex.ofReal_one, mul_one,
          Complex.ofReal_re]
        exact hc₁_le1
      · change (Matrix.trace ((c₂ : ℂ) • rankOneProj (b j₀))).re ≤ 1
        rw [trace_smul, trace_rankOneProj, hb_norm j₀, smul_eq_mul, Complex.ofReal_one, mul_one,
          Complex.ofReal_re]
        exact hc₂_le1
    have hfid₀_ge : Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) ≤
        rootFidelity P₀ Q₀ := by
      let e1 : Fin 1 → ℂ := fun _ => 1
      let R₀ : Matrix (Fin D) (Fin 1) ℂ := outerMat ((Real.sqrt c₁ : ℂ) • a i₀) e1
      let S₀ : Matrix (Fin D) (Fin 1) ℂ := outerMat ((Real.sqrt c₂ : ℂ) • b j₀) e1
      have hin1 : innerVec e1 e1 = 1 := by simp [innerVec, dotProduct, e1]
      have hRR : R₀ * R₀ᴴ = P₀ := by
        change outerMat ((Real.sqrt c₁ : ℂ) • a i₀) e1 *
            (outerMat ((Real.sqrt c₁ : ℂ) • a i₀) e1)ᴴ = (c₁ : ℂ) • outerMat (a i₀) (a i₀)
        rw [outerMat_conjTranspose, outerMat_mul_outerMat, hin1, one_smul]
        ext i j
        simp only [outerMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
          star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hsq1 : (Real.sqrt c₁ : ℂ) * (Real.sqrt c₁ : ℂ) = (c₁ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hc₁_pos)]
        calc
          (Real.sqrt c₁ : ℂ) * a i₀ i * ((Real.sqrt c₁ : ℂ) * (starRingEnd ℂ) (a i₀ j))
              = ((Real.sqrt c₁ : ℂ) * (Real.sqrt c₁ : ℂ)) * (a i₀ i * (starRingEnd ℂ) (a i₀ j)) := by ring
          _ = (c₁ : ℂ) * (a i₀ i * (starRingEnd ℂ) (a i₀ j)) := by rw [hsq1]
      have hSS : S₀ * S₀ᴴ = Q₀ := by
        change outerMat ((Real.sqrt c₂ : ℂ) • b j₀) e1 *
            (outerMat ((Real.sqrt c₂ : ℂ) • b j₀) e1)ᴴ = (c₂ : ℂ) • outerMat (b j₀) (b j₀)
        rw [outerMat_conjTranspose, outerMat_mul_outerMat, hin1, one_smul]
        ext i j
        simp only [outerMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
          star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hsq2 : (Real.sqrt c₂ : ℂ) * (Real.sqrt c₂ : ℂ) = (c₂ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hc₂_pos)]
        calc
          (Real.sqrt c₂ : ℂ) * b j₀ i * ((Real.sqrt c₂ : ℂ) * (starRingEnd ℂ) (b j₀ j))
              = ((Real.sqrt c₂ : ℂ) * (Real.sqrt c₂ : ℂ)) * (b j₀ i * (starRingEnd ℂ) (b j₀ j)) := by ring
          _ = (c₂ : ℂ) * (b j₀ i * (starRingEnd ℂ) (b j₀ j)) := by rw [hsq2]
      have hbound := norm_trace_le_rootFidelity_of_loewner hP₀_psd hQ₀_psd
        (by rw [hRR]; exact LoewnerLE.refl P₀) (by rw [hSS]; exact LoewnerLE.refl Q₀)
      have htrRS : ‖Matrix.trace (R₀ᴴ * S₀)‖ =
          Real.sqrt c₁ * Real.sqrt c₂ * ‖innerVec (a i₀) (b j₀)‖ := by
        change ‖Matrix.trace ((outerMat ((Real.sqrt c₁ : ℂ) • a i₀) e1)ᴴ *
            outerMat ((Real.sqrt c₂ : ℂ) • b j₀) e1)‖ = _
        rw [outerMat_conjTranspose, outerMat_mul_outerMat, innerVec_smul_left, innerVec_smul_right,
          RCLike.star_def, Complex.conj_ofReal, trace_smul, trace_outerMat, hin1, smul_eq_mul, mul_one,
          norm_mul, norm_mul, norm_ofReal_eq_of_nonneg (Real.sqrt_nonneg _),
          norm_ofReal_eq_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      rw [htrRS] at hbound
      have hrt_c₁ : Real.sqrt c₁ = Real.exp (-((n : ℝ) / 2) * max (x_wt i₀ - x) 0) := by
        have h2 : (Real.exp (-((n : ℝ) / 2) * max (x_wt i₀ - x) 0)) ^ 2 = c₁ := by
          dsimp [c₁]; rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← h2, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
      have hrt_c₂ : Real.sqrt c₂ = Real.exp (-((n : ℝ) / 2) * max (y_wt j₀ - y) 0) := by
        have h2 : (Real.exp (-((n : ℝ) / 2) * max (y_wt j₀ - y) 0)) ^ 2 = c₂ := by
          dsimp [c₂]; rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← h2, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
      have hexp_prod : Real.sqrt c₁ * Real.sqrt c₂ * ‖innerVec (a i₀) (b j₀)‖ =
          Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) := by
        rw [hrt_c₁, hrt_c₂, hz_norm_exp ij₀ hij₀, ← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold SpectralOverlapData.discreteEnvelope
        rw [hLn_eq]
        dsimp [S, i₀, j₀]
        ring
      rwa [← hexp_prod]
    have hmax_low : Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) ≤
        blockMaxRootFidelity n A B x y :=
      le_trans hfid₀_ge (le_blockMaxRootFidelity hfeas₀)
    have hmax_pos : 0 < blockMaxRootFidelity n A B x y :=
      lt_of_lt_of_le (Real.exp_pos _) hmax_low
    -- A2: Upper bound on `blockMaxRootFidelity`: `blockMaxRootFidelity ≤ D² exp(-(n/2) L_n(x, y))`
    have hmax_high : blockMaxRootFidelity n A B x y ≤
        ((D : ℝ) ^ 2) * Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) := by
      refine blockMaxRootFidelity_le_of_forall hA.1 hB.1 fun P Q hfeas => ?_
      rcases exists_contraction_factors_rootFidelity hfeas.1 hfeas.2.1 with
        ⟨R, Sm, hRP, hSQ, htr_eq⟩
      rw [← htr_eq]
      -- Expand `Tr(Rᴴ * Sm) = Tr(Rᴴ * (∑ i, |a_i⟩⟨a_i|) * (∑ j, |b_j⟩⟨b_j|) * Sm)`
      have hIA : ∑ i : Fin D, rankOneProj (a i) = 1 := unitary_sum_rankOneProj_eq_one hUAA
      have hIB : ∑ j : Fin D, rankOneProj (b j) = 1 := unitary_sum_rankOneProj_eq_one hUBB
      have htr_sum : Matrix.trace (Rᴴ * Sm) =
          ∑ i : Fin D, ∑ j : Fin D,
            innerVec (a i) (b j) * innerVec (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i) := by
        conv_lhs => rw [← Matrix.mul_one Rᴴ, ← hIA, ← Matrix.one_mul Sm, ← hIB]
        rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.sum_mul, Matrix.mul_sum, trace_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold rankOneProj
        have hassoc : Rᴴ * outerMat (a i) (a i) * (outerMat (b j) (b j) * Sm) =
            Rᴴ * (outerMat (a i) (a i) * outerMat (b j) (b j)) * Sm := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, outerMat_mul_outerMat, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
        congr 1
        have hout_RS : Rᴴ * outerMat (a i) (b j) * Sm =
            outerMat (Rᴴ *ᵥ a i) (Smᴴ *ᵥ b j) := by
          ext k l
          simp only [Matrix.mul_apply, outerMat, Matrix.of_apply, mulVec, dotProduct,
            conjTranspose_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring
        rw [hout_RS, trace_outerMat]
      -- Bound `normSqVec (Rᴴ *ᵥ a i)` via `R * Rᴴ ≼ₗ P`, `P ≼ₗ exp(n x) A`, and `Tr P ≤ 1`
      have hRa_quad : ∀ i : Fin D, normSqVec (Rᴴ *ᵥ a i) ≤ (vecQuad P (a i)).re := by
        intro i
        have h1 : normSqVec (Rᴴ *ᵥ a i) = (vecQuad (R * Rᴴ) (a i)).re := by
          rw [← innerVec_self_re, innerVec_mulVec, mulVec_mulVec, conjTranspose_conjTranspose,
            ← innerVec_conj_symm (a i) ((R * Rᴴ) *ᵥ a i), RCLike.star_def, Complex.conj_re]
          rfl
        rw [h1]
        have hnn := hRP.2 (a i)
        rw [vecQuad_sub, Complex.sub_re] at hnn
        linarith only [hnn]
      have hPa_le_one : ∀ i : Fin D, (vecQuad P (a i)).re ≤ 1 := by
        intro i
        have htrP : (Matrix.trace P).re = ∑ k : Fin D, (vecQuad P (a k)).re := by
          have hcyc : Matrix.trace P = Matrix.trace (UAᴴ * P * UA) := by
            rw [Matrix.trace_mul_cycle UAᴴ P UA, hUAA, Matrix.one_mul]
          rw [hcyc]
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← vecQuad_stdBasis (UAᴴ * P * UA) k]
          have hconj_UA : UAᴴ * P * UA = UAᴴ * P * (UAᴴ)ᴴ := by
            rw [conjTranspose_conjTranspose]
          rw [hconj_UA, vecQuad_conj, conjTranspose_conjTranspose]
        have hle_tr : (vecQuad P (a i)).re ≤ (Matrix.trace P).re := by
          rw [htrP]
          exact Finset.single_le_sum (fun k _ => hfeas.1.2 (a k)) (Finset.mem_univ i)
        exact le_trans hle_tr hfeas.2.2.2.2.1
      have hPa_le_A : ∀ i : Fin D, (vecQuad P (a i)).re ≤ Real.exp ((n : ℝ) * x) * α i := by
        intro i
        have hUA_i : UAᴴ *ᵥ a i = Pi.single i 1 := by
          dsimp [a]; rw [mulVec_mulVec, hUA, one_mulVec]
        have hqA : (vecQuad A (a i)).re = α i := by
          have hq : vecQuad A (a i) = (α i : ℂ) := by
            conv_lhs => rw [isHermitian_spectral_eq hAH]
            rw [vecQuad_conj, hUA_i, vecQuad_stdBasis, diagonal_apply_eq]
          rw [hq, Complex.ofReal_re]
        have hnn := hfeas.2.2.1.2 (a i)
        rw [vecQuad_sub, Complex.sub_re, vecQuad_smul_real, hqA] at hnn
        linarith only [hnn]
      -- Analogous bounds for `Smᴴ *ᵥ b j` via `Sm * Smᴴ = Q`
      have hSb_quad : ∀ j : Fin D, normSqVec (Smᴴ *ᵥ b j) = (vecQuad Q (b j)).re := by
        intro j
        rw [← innerVec_self_re, innerVec_mulVec, mulVec_mulVec, conjTranspose_conjTranspose,
          hSQ, ← innerVec_conj_symm (b j) (Q *ᵥ b j), RCLike.star_def, Complex.conj_re]
        rfl
      have hQb_le_one : ∀ j : Fin D, (vecQuad Q (b j)).re ≤ 1 := by
        intro j
        have htrQ : (Matrix.trace Q).re = ∑ k : Fin D, (vecQuad Q (b k)).re := by
          have hcyc : Matrix.trace Q = Matrix.trace (UBᴴ * Q * UB) := by
            rw [Matrix.trace_mul_cycle UBᴴ Q UB, hUBB, Matrix.one_mul]
          rw [hcyc]
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← vecQuad_stdBasis (UBᴴ * Q * UB) k]
          have hconj_UB : UBᴴ * Q * UB = UBᴴ * Q * (UBᴴ)ᴴ := by
            rw [conjTranspose_conjTranspose]
          rw [hconj_UB, vecQuad_conj, conjTranspose_conjTranspose]
        have hle_tr : (vecQuad Q (b j)).re ≤ (Matrix.trace Q).re := by
          rw [htrQ]
          exact Finset.single_le_sum (fun k _ => hfeas.2.1.2 (b k)) (Finset.mem_univ j)
        exact le_trans hle_tr hfeas.2.2.2.2.2
      have hQb_le_B : ∀ j : Fin D, (vecQuad Q (b j)).re ≤ Real.exp ((n : ℝ) * y) * β j := by
        intro j
        have hUB_j : UBᴴ *ᵥ b j = Pi.single j 1 := by
          dsimp [b]; rw [mulVec_mulVec, hUB, one_mulVec]
        have hqB : (vecQuad B (b j)).re = β j := by
          have hq : vecQuad B (b j) = (β j : ℂ) := by
            conv_lhs => rw [isHermitian_spectral_eq hBH]
            rw [vecQuad_conj, hUB_j, vecQuad_stdBasis, diagonal_apply_eq]
          rw [hq, Complex.ofReal_re]
        have hnn := hfeas.2.2.2.1.2 (b j)
        rw [vecQuad_sub, Complex.sub_re, vecQuad_smul_real, hqB] at hnn
        linarith only [hnn]
      -- Termwise bound: for EVERY `(i, j)`, `‖term(i, j)‖ ≤ exp(-(n/2) L_n(x, y))`
      have hterm_le : ∀ (i j : Fin D),
          ‖innerVec (a i) (b j) * innerVec (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i)‖ ≤
            Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) := by
        intro i j
        by_cases hi : 0 < α i
        · by_cases hj : 0 < β j
          · by_cases hov : 0 < Complex.normSq (innerVec (a i) (b j))
            · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
              have hij𝒪 : (i, j) ∈ 𝒪 := Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hiI, hjJ⟩, hov⟩
              have hRa_le : normVec (Rᴴ *ᵥ a i) ≤
                  Real.exp (-((n : ℝ) / 2) * max (x_wt i - x) 0) := by
                have hsq_le : normSqVec (Rᴴ *ᵥ a i) ≤
                    Real.exp (-(n : ℝ) * max (x_wt i - x) 0) := by
                  rcases max_choice (x_wt i - x) 0 with hpos_x | hzero_x
                  · rw [hpos_x]
                    have hexp_eq : Real.exp (-(n : ℝ) * (x_wt i - x)) =
                        Real.exp ((n : ℝ) * x) * α i := by
                      rw [← hx_exp i hiI, ← Real.exp_add]
                      congr 1; ring
                    rw [hexp_eq]
                    exact le_trans (hRa_quad i) (hPa_le_A i)
                  · rw [hzero_x, mul_zero, Real.exp_zero]
                    exact le_trans (hRa_quad i) (hPa_le_one i)
                have hrt := Real.sqrt_le_sqrt hsq_le
                have hexp_rt : Real.sqrt (Real.exp (-(n : ℝ) * max (x_wt i - x) 0)) =
                    Real.exp (-((n : ℝ) / 2) * max (x_wt i - x) 0) := by
                  have h2 : (Real.exp (-((n : ℝ) / 2) * max (x_wt i - x) 0)) ^ 2 =
                      Real.exp (-(n : ℝ) * max (x_wt i - x) 0) := by
                    rw [sq, ← Real.exp_add]; congr 1; ring
                  rw [← h2, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
                rwa [hexp_rt] at hrt
              have hSb_le : normVec (Smᴴ *ᵥ b j) ≤
                  Real.exp (-((n : ℝ) / 2) * max (y_wt j - y) 0) := by
                have hsq_le : normSqVec (Smᴴ *ᵥ b j) ≤
                    Real.exp (-(n : ℝ) * max (y_wt j - y) 0) := by
                  rcases max_choice (y_wt j - y) 0 with hpos_y | hzero_y
                  · rw [hpos_y]
                    have hexp_eq : Real.exp (-(n : ℝ) * (y_wt j - y)) =
                        Real.exp ((n : ℝ) * y) * β j := by
                      rw [← hy_exp j hjJ, ← Real.exp_add]
                      congr 1; ring
                    rw [hexp_eq, hSb_quad j]
                    exact hQb_le_B j
                  · rw [hzero_y, mul_zero, Real.exp_zero, hSb_quad j]
                    exact hQb_le_one j
                have hrt := Real.sqrt_le_sqrt hsq_le
                have hexp_rt : Real.sqrt (Real.exp (-(n : ℝ) * max (y_wt j - y) 0)) =
                    Real.exp (-((n : ℝ) / 2) * max (y_wt j - y) 0) := by
                  have h2 : (Real.exp (-((n : ℝ) / 2) * max (y_wt j - y) 0)) ^ 2 =
                      Real.exp (-(n : ℝ) * max (y_wt j - y) 0) := by
                    rw [sq, ← Real.exp_add]; congr 1; ring
                  rw [← h2, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
                rwa [hexp_rt] at hrt
              rw [norm_mul, hz_norm_exp (i, j) hij𝒪]
              have hcs := norm_innerVec_le (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i)
              have hprod : Real.exp (-((n : ℝ) / 2) * z_ov i j) *
                  ‖innerVec (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i)‖ ≤
                  Real.exp (-((n : ℝ) / 2) *
                    (z_ov i j + max (x_wt i - x) 0 + max (y_wt j - y) 0)) := by
                calc
                  Real.exp (-((n : ℝ) / 2) * z_ov i j) *
                      ‖innerVec (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i)‖
                      ≤ Real.exp (-((n : ℝ) / 2) * z_ov i j) *
                          (normVec (Smᴴ *ᵥ b j) * normVec (Rᴴ *ᵥ a i)) :=
                        mul_le_mul_of_nonneg_left hcs (le_of_lt (Real.exp_pos _))
                  _ ≤ Real.exp (-((n : ℝ) / 2) * z_ov i j) *
                        (Real.exp (-((n : ℝ) / 2) * max (y_wt j - y) 0) *
                          Real.exp (-((n : ℝ) / 2) * max (x_wt i - x) 0)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul hSb_le hRa_le (normVec_nonneg _)
                            (le_of_lt (Real.exp_pos _)))
                          (le_of_lt (Real.exp_pos _))
                  _ = Real.exp (-((n : ℝ) / 2) *
                        (z_ov i j + max (x_wt i - x) 0 + max (y_wt j - y) 0)) := by
                        rw [← Real.exp_add, ← Real.exp_add]
                        congr 1; ring
              refine le_trans hprod (Real.exp_le_exp.mpr ?_)
              have hinf_le : S.discreteEnvelope x y ≤
                  z_ov i j + max (x_wt i - x) 0 + max (y_wt j - y) 0 :=
                Finset.inf'_le _ hij𝒪
              nlinarith only [hn_pos, hinf_le]
            · have h0 : innerVec (a i) (b j) = 0 :=
                Complex.normSq_eq_zero.mp (le_antisymm (not_lt.mp hov) (Complex.normSq_nonneg _))
              rw [h0, zero_mul, norm_zero]
              exact le_of_lt (Real.exp_pos _)
          · have hβ0 : β j = 0 := le_antisymm (not_lt.mp hj) (hβ_nn j)
            have hSb0 : Smᴴ *ᵥ b j = 0 := by
              apply normSqVec_eq_zero_iff.mp
              have hle := hQb_le_B j
              rw [hβ0, mul_zero, ← hSb_quad j] at hle
              exact le_antisymm hle (normSqVec_nonneg _)
            rw [hSb0]
            simp only [innerVec, dotProduct, Pi.zero_apply, star_zero, zero_mul,
              Finset.sum_const_zero, mul_zero, norm_zero]
            exact le_of_lt (Real.exp_pos _)
        · have hα0 : α i = 0 := le_antisymm (not_lt.mp hi) (hα_nn i)
          have hRa0 : Rᴴ *ᵥ a i = 0 := by
            apply normSqVec_eq_zero_iff.mp
            have hle := le_trans (hRa_quad i) (hPa_le_A i)
            rw [hα0, mul_zero] at hle
            exact le_antisymm hle (normSqVec_nonneg _)
          rw [hRa0]
          simp only [innerVec, dotProduct, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, norm_zero]
          exact le_of_lt (Real.exp_pos _)
      calc
        (Matrix.trace (Rᴴ * Sm)).re ≤ ‖Matrix.trace (Rᴴ * Sm)‖ := Complex.re_le_norm _
        _ ≤ ∑ i : Fin D, ‖∑ j : Fin D,
              innerVec (a i) (b j) * innerVec (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i)‖ := by
              rw [htr_sum]; exact norm_sum_le _ _
        _ ≤ ∑ i : Fin D, ∑ j : Fin D,
              ‖innerVec (a i) (b j) * innerVec (Smᴴ *ᵥ b j) (Rᴴ *ᵥ a i)‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ _i : Fin D, ∑ _j : Fin D,
              Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
        _ = ((D : ℝ) ^ 2) * Real.exp (-((n : ℝ) / 2) * S.discreteEnvelope x y) := by
              simp [Finset.sum_const, sq, mul_assoc]
    -- A3: Convert `hmax_low` and `hmax_high` to `blockJointExponentPotential` via `Real.log`!
    unfold blockJointExponentPotential
    have hlog_low := Real.log_le_log (Real.exp_pos _) hmax_low
    rw [Real.log_exp] at hlog_low
    have hlog_high := Real.log_le_log hmax_pos hmax_high
    rw [Real.log_mul (pow_ne_zero 2 (ne_of_gt hD_real_pos)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at hlog_high
    push_cast at hlog_high
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hlog_high (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
      have halg1 : (2 / (n : ℝ)) *
          (2 * Real.log (D : ℝ) + -((n : ℝ) / 2) * S.discreteEnvelope x y) =
          4 * Real.log (D : ℝ) / (n : ℝ) - S.discreteEnvelope x y := by
        field_simp [hn_ne]; ring
      linarith only [hmul, halg1]
    · have hmul := mul_le_mul_of_nonneg_left hlog_low (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
      have halg2 : (2 / (n : ℝ)) * (-((n : ℝ) / 2) * S.discreteEnvelope x y) =
          -S.discreteEnvelope x y := by
        field_simp [hn_ne]
      linarith only [hmul, halg2]
  -- PART B: Proof of Equation (3) (Spectral Log-Moment Sandwich on `[0, 1]²`)
  · intro u v hu0 hu1 hv0 hv1
    -- Helper: general matrix norm sandwich in eigenbases `UA, UB` for `M = A^s * B^t` (`2s = u₀, 2t = v₀`)
    let s : ℝ := if u + v ≤ 0 then 0 else u / 2
    let t : ℝ := if u + v ≤ 0 then 0 else v / 2
    have h2s : 2 * s = u := by
      dsimp [s]
      split_ifs with huv0
      · linarith only [hu0, hv0, huv0]
      · ring
    have h2t : 2 * t = v := by
      dsimp [t]
      split_ifs with huv0
      · linarith only [hu0, hv0, huv0]
      · ring
    let M : Matrix (Fin D) (Fin D) ℂ := matPosRpow A s * matPosRpow B t
    let dA : Fin D → ℝ := fun i => if 0 < α i then (α i) ^ s else 0
    let dB : Fin D → ℝ := fun j => if 0 < β j then (β j) ^ t else 0
    have hAs : matPosRpow A s = UA * Matrix.diagonal (fun i => (dA i : ℂ)) * UAᴴ :=
      matPosRpow_eq_of_unitary_diag hAH hUA hUAA α (isHermitian_spectral_eq hAH) s
    have hBt : matPosRpow B t = UB * Matrix.diagonal (fun j => (dB j : ℂ)) * UBᴴ :=
      matPosRpow_eq_of_unitary_diag hBH hUB hUBB β (isHermitian_spectral_eq hBH) t
    let G : Matrix (Fin D) (Fin D) ℂ := UAᴴ * M * UB
    have hG_entry : ∀ i j : Fin D,
        G i j = (dA i : ℂ) * (dB j : ℂ) * innerVec (a i) (b j) := by
      intro i j
      have hG_eq : G = Matrix.diagonal (fun i => (dA i : ℂ)) * (UAᴴ * UB) *
          Matrix.diagonal (fun j => (dB j : ℂ)) := by
        dsimp [G, M]
        rw [hAs, hBt]
        calc
          UAᴴ * ((UA * Matrix.diagonal (fun i => (dA i : ℂ)) * UAᴴ) *
              (UB * Matrix.diagonal (fun j => (dB j : ℂ)) * UBᴴ)) * UB
              = (UAᴴ * UA) * Matrix.diagonal (fun i => (dA i : ℂ)) * (UAᴴ * UB) *
                  Matrix.diagonal (fun j => (dB j : ℂ)) * (UBᴴ * UB) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (dA i : ℂ)) * (UAᴴ * UB) *
                Matrix.diagonal (fun j => (dB j : ℂ)) := by
                rw [hUA, hUB, Matrix.one_mul, Matrix.mul_one]
      rw [hG_eq, mul_diagonal, diagonal_mul]
      have hUAB : (UAᴴ * UB) i j = innerVec (a i) (b j) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, innerVec, dotProduct,
          Pi.star_apply, a, b, mulVec]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (∑ x : Fin D, UA k x * (Pi.single i 1 : Fin D → ℂ) x) = UA k i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
        have h2 : (∑ x : Fin D, UB k x * (Pi.single j 1 : Fin D → ℂ) x) = UB k j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
        rw [h1, h2]
      rw [hUAB]
      ring
    have hMM_conj : M * Mᴴ = UA * (G * Gᴴ) * UAᴴ := by
      dsimp [G]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose]
      calc
        M * Mᴴ = (UA * UAᴴ) * M * (UB * UBᴴ) * Mᴴ * (UA * UAᴴ) := by
          rw [hUAA, hUBB]; simp
        _ = UA * ((UAᴴ * M * UB) * (UBᴴ * (Mᴴ * UA))) * UAᴴ := by
          simp only [Matrix.mul_assoc]
    let m_max : ℝ := Real.exp (-((n : ℝ) / 2) * S.discreteMomentMin u v)
    have hm_pos : 0 < m_max := Real.exp_pos _
    have hG_norm_eq : ∀ ij ∈ 𝒪,
        ‖G ij.1 ij.2‖ = Real.exp (-((n : ℝ) / 2) *
          (z_ov ij.1 ij.2 + u * x_wt ij.1 + v * y_wt ij.2)) := by
      intro ij hij
      have hmem_prod := S.posOverlap_subset hij
      rcases Finset.mem_product.mp hmem_prod with ⟨hiI, hjJ⟩
      have hi_pos : 0 < α ij.1 := (Finset.mem_filter.mp hiI).2
      have hj_pos : 0 < β ij.2 := (Finset.mem_filter.mp hjJ).2
      rw [hG_entry, norm_mul, norm_mul, hz_norm_exp ij hij]
      have hdA_val : ‖(dA ij.1 : ℂ)‖ = Real.exp (-((n : ℝ) / 2) * (u * x_wt ij.1)) := by
        dsimp [dA]
        simp only [hi_pos, ↓reduceIte]
        rw [norm_ofReal_eq_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hi_pos s)),
          ← hx_exp ij.1 hiI, ← Real.exp_mul]
        congr 1
        rw [← h2s]; ring
      have hdB_val : ‖(dB ij.2 : ℂ)‖ = Real.exp (-((n : ℝ) / 2) * (v * y_wt ij.2)) := by
        dsimp [dB]
        simp only [hj_pos, ↓reduceIte]
        rw [norm_ofReal_eq_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hj_pos t)),
          ← hy_exp ij.2 hjJ, ← Real.exp_mul]
        congr 1
        rw [← h2t]; ring
      rw [hdA_val, hdB_val, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hG_norm_le : ∀ i j : Fin D, ‖G i j‖ ≤ m_max := by
      intro i j
      by_cases hi : 0 < α i
      · by_cases hj : 0 < β j
        · by_cases hov : 0 < Complex.normSq (innerVec (a i) (b j))
          · have hij𝒪 : (i, j) ∈ 𝒪 := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, hov⟩
            rw [hG_norm_eq (i, j) hij𝒪]
            refine Real.exp_le_exp.mpr ?_
            have hle : S.discreteMomentMin u v ≤ z_ov i j + u * x_wt i + v * y_wt j :=
              Finset.inf'_le _ hij𝒪
            nlinarith only [hn_pos, hle]
          · have h0 : innerVec (a i) (b j) = 0 :=
              Complex.normSq_eq_zero.mp (le_antisymm (not_lt.mp hov) (Complex.normSq_nonneg _))
            rw [hG_entry, h0, mul_zero, norm_zero]
            exact le_of_lt hm_pos
        · have hdB0 : dB j = 0 := by simp [dB, hj]
          rw [hG_entry, hdB0, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
          exact le_of_lt hm_pos
      · have hdA0 : dA i = 0 := by simp [dA, hi]
        rw [hG_entry, hdA0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
        exact le_of_lt hm_pos
    rcases Finset.exists_mem_eq_inf' S.posOverlap_nonempty
      (fun ij => S.overlapLog ij.1 ij.2 + u * S.weightLogA ij.1 + v * S.weightLogB ij.2) with
      ⟨ij_m, hij_m, hmin_m⟩
    have hG_attain : ‖G ij_m.1 ij_m.2‖ = m_max := by
      rw [hG_norm_eq ij_m hij_m]
      dsimp [m_max]
      unfold SpectralOverlapData.discreteMomentMin
      rw [hmin_m]
    -- Compare eigenvalues of `M * Mᴴ` with `m_max²` and `D² m_max²`!
    let hGG : (G * Gᴴ).IsHermitian := (isPSD_mul_conjTranspose G).1
    let VG : Matrix (Fin D) (Fin D) ℂ := hGG.eigenvectorUnitary
    have hVG : VGᴴ * VG = 1 := unitary_conjTranspose_mul hGG.eigenvectorUnitary
    have hVGG : VG * VGᴴ = 1 := unitary_mul_conjTranspose hGG.eigenvectorUnitary
    let W_unitary : Matrix (Fin D) (Fin D) ℂ := UA * VG
    have hWU : W_unitaryᴴ * W_unitary = 1 := by
      dsimp [W_unitary]; rw [conjTranspose_mul]
      calc
        VGᴴ * UAᴴ * (UA * VG) = VGᴴ * (UAᴴ * UA) * VG := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUA, Matrix.mul_one, hVG]
    have hWUU : W_unitary * W_unitaryᴴ = 1 := by
      dsimp [W_unitary]; rw [conjTranspose_mul]
      calc
        UA * VG * (VGᴴ * UAᴴ) = UA * (VG * VGᴴ) * UAᴴ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hVGG, Matrix.mul_one, hUAA]
    have hMM_diag : M * Mᴴ =
        W_unitary * Matrix.diagonal (fun k => (hGG.eigenvalues k : ℂ)) * W_unitaryᴴ := by
      have hspecG : G * Gᴴ =
          VG * Matrix.diagonal (fun k => (hGG.eigenvalues k : ℂ)) * VGᴴ :=
        isHermitian_spectral_eq hGG
      conv_lhs => rw [hMM_conj, hspecG]
      dsimp [W_unitary]
      rw [conjTranspose_mul UA VG]
      simp only [Matrix.mul_assoc]
    have hne_D : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD_pos⟩, Finset.mem_univ _⟩
    -- 1. `m_max^2 ≤ sup' hGG.eigenvalues`
    have hm_sq_le_sup : m_max ^ 2 ≤ Finset.univ.sup' hne_D hGG.eigenvalues := by
      rw [← hG_attain, Complex.sq_norm]
      have hrow_le : Complex.normSq (G ij_m.1 ij_m.2) ≤ ((G * Gᴴ) ij_m.1 ij_m.1).re := by
        have hsum : ((G * Gᴴ) ij_m.1 ij_m.1).re =
            ∑ l : Fin D, Complex.normSq (G ij_m.1 l) := by
          simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
            self_mul_conj_eq_normSq, Complex.ofReal_re]
        rw [hsum]
        exact Finset.single_le_sum (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ ij_m.2)
      refine le_trans hrow_le ?_
      rw [← vecQuad_stdBasis (G * Gᴴ) ij_m.1]
      let w : Fin D → ℂ := VGᴴ *ᵥ Pi.single ij_m.1 1
      have hw_norm : normSqVec w = 1 := by
        rw [← innerVec_self_re]
        dsimp [w]
        rw [innerVec_mulVec, conjTranspose_conjTranspose, mulVec_mulVec, hVGG, one_mulVec,
          innerVec_self_re]
        simp [normSqVec, Finset.sum_eq_single ij_m.1]
      have hq : (vecQuad (G * Gᴴ) (Pi.single ij_m.1 1)).re =
          ∑ k : Fin D, hGG.eigenvalues k * Complex.normSq (w k) := by
        conv_lhs => rw [isHermitian_spectral_eq hGG]
        rw [vecQuad_conj]
        change (innerVec w (Matrix.diagonal (fun k => (hGG.eigenvalues k : ℂ)) *ᵥ w)).re = _
        simp only [innerVec, dotProduct, mulVec, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · rw [diagonal_apply_eq]
          have hcomm : star (w k) * ((hGG.eigenvalues k : ℂ) * w k) =
              (hGG.eigenvalues k : ℂ) * (star (w k) * w k) := by ring
          rw [hcomm, conj_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
        · intro l _ hlk; simp [diagonal_apply_ne _ (Ne.symm hlk)]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
      rw [hq]
      calc
        ∑ k : Fin D, hGG.eigenvalues k * Complex.normSq (w k)
            ≤ ∑ k : Fin D, (Finset.univ.sup' hne_D hGG.eigenvalues) * Complex.normSq (w k) := by
              refine Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_right
                  (Finset.le_sup' hGG.eigenvalues (Finset.mem_univ k))
                  (Complex.normSq_nonneg _)
        _ = (Finset.univ.sup' hne_D hGG.eigenvalues) * normSqVec w := by
              rw [← Finset.mul_sum]; rfl
        _ = Finset.univ.sup' hne_D hGG.eigenvalues := by rw [hw_norm, mul_one]
    -- 2. For every `k : Fin D`, `hGG.eigenvalues k ≤ (D * m_max)^2`
    have hev_le_Dm : ∀ k : Fin D, hGG.eigenvalues k ≤ ((D : ℝ) * m_max) ^ 2 := by
      intro k
      have htr_ev : ∑ l : Fin D, hGG.eigenvalues l = (Matrix.trace (G * Gᴴ)).re := by
        conv_rhs => rw [isHermitian_spectral_eq hGG]
        rw [Matrix.trace_mul_cycle VG _ VGᴴ, hVG, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag]
      have htr_frob : (Matrix.trace (G * Gᴴ)).re ≤ ((D : ℝ) * m_max) ^ 2 := by
        have hf : (Matrix.trace (G * Gᴴ)).re =
            ∑ i : Fin D, ∑ j : Fin D, ‖G i j‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
            Complex.re_sum, self_mul_conj_eq_normSq, Complex.ofReal_re, Complex.sq_norm]
        rw [hf]
        calc
          ∑ i : Fin D, ∑ j : Fin D, ‖G i j‖ ^ 2
              ≤ ∑ _i : Fin D, ∑ _j : Fin D, m_max ^ 2 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (hG_norm_le i j) 2
          _ = ((D : ℝ) * m_max) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      calc
        hGG.eigenvalues k ≤ ∑ l : Fin D, hGG.eigenvalues l :=
          Finset.single_le_sum (fun l _ => (isPSD_mul_conjTranspose G).eigenvalues_nonneg l)
            (Finset.mem_univ k)
        _ ≤ ((D : ℝ) * m_max) ^ 2 := by rw [htr_ev]; exact htr_frob
    -- Split `u + v ≤ 0` vs `0 < u + v` in `pairLogMoment A B u v`
    unfold pairLogMoment
    by_cases huv0 : u + v ≤ 0
    · -- Origin case `(u, v) = (0, 0)` (`M = supportProj A * supportProj B`)
      simp only [huv0, ↓reduceIte]
      have hM_supp : M = supportProj A * supportProj B := by
        dsimp [M, s, t, supportProj]
        simp [huv0]
      rw [← hM_supp]
      have hop_sq := opNorm_sq_eq_of_unitary_diag hD_pos M hWU hWUU hGG.eigenvalues
        (fun k => (isPSD_mul_conjTranspose G).eigenvalues_nonneg k) hMM_diag
      have hop_low : m_max ≤ opNorm M := by
        have h1 : m_max ^ 2 ≤ (opNorm M) ^ 2 := by rw [hop_sq]; exact hm_sq_le_sup
        have hrt := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (le_of_lt hm_pos), Real.sqrt_sq (opNorm_nonneg M)] at hrt
      have hop_high : opNorm M ≤ ((D : ℝ) ^ 2) * m_max := by
        have h1 : (opNorm M) ^ 2 ≤ ((D : ℝ) * m_max) ^ 2 := by
          rw [hop_sq]; exact Finset.sup'_le hne_D _ fun k _ => hev_le_Dm k
        have hrt := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (opNorm_nonneg M),
          Real.sqrt_sq (mul_nonneg (le_of_lt hD_real_pos) (le_of_lt hm_pos))] at hrt
        have hD_D2 : (D : ℝ) * m_max ≤ ((D : ℝ) ^ 2) * m_max := by
          have hsqD : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hD_ge1]
          exact mul_le_mul_of_nonneg_right hsqD (le_of_lt hm_pos)
        exact le_trans hrt hD_D2
      have hop_pos : 0 < opNorm M := lt_of_lt_of_le hm_pos hop_low
      have hlog1 := Real.log_le_log hm_pos hop_low
      have hlog2 := Real.log_le_log hop_pos hop_high
      dsimp [m_max] at hlog1 hlog2
      rw [Real.log_exp] at hlog1
      rw [Real.log_mul (pow_ne_zero 2 (ne_of_gt hD_real_pos)) (ne_of_gt (Real.exp_pos _)),
        Real.log_pow, Real.log_exp] at hlog2
      push_cast at hlog2
      constructor
      · have hm1 := mul_le_mul_of_nonneg_left hlog1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
        have ha1 : (2 / (n : ℝ)) * (-((n : ℝ) / 2) * S.discreteMomentMin u v) =
            -S.discreteMomentMin u v := by field_simp [hn_ne]
        have ha2 : (1 / (n : ℝ)) * (-2 * Real.log (opNorm M)) =
            -(2 / (n : ℝ)) * Real.log (opNorm M) := by ring
        linarith only [hm1, ha1, ha2]
      · have hm2 := mul_le_mul_of_nonneg_left hlog2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
        have ha1 : (2 / (n : ℝ)) *
            (2 * Real.log (D : ℝ) + -((n : ℝ) / 2) * S.discreteMomentMin u v) =
            4 * Real.log (D : ℝ) / (n : ℝ) - S.discreteMomentMin u v := by
          field_simp [hn_ne]; ring
        have ha2 : (1 / (n : ℝ)) * (-2 * Real.log (opNorm M)) =
            -(2 / (n : ℝ)) * Real.log (opNorm M) := by ring
        linarith only [hm2, ha1, ha2]
    · -- Interior/boundary case `0 < u + v` (`p = 2 / (u + v) ≥ 1`)
      simp only [huv0, ↓reduceIte]
      have huv_pos : 0 < u + v := lt_of_not_ge huv0
      let p : ℝ := 2 / (u + v)
      have hp_ge1 : 1 ≤ p := by
        dsimp [p]
        rw [le_div_iff₀ huv_pos]
        linarith only [hu1, hv1]
      have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge1
      have hp_ne : p ≠ 0 := ne_of_gt hp_pos
      have hM_uv : M = matPosRpow A (u / 2) * matPosRpow B (v / 2) := by
        dsimp [M, s, t]
        simp [huv0]
      rw [← hM_uv]
      have hsch_pow := schattenNormPow_eq_of_unitary_diag M hWU hWUU hGG.eigenvalues
        (fun k => (isPSD_mul_conjTranspose G).eigenvalues_nonneg k) hMM_diag p
      -- Lower bound: `m_max ^ p ≤ schattenNormPow M p`
      rcases Finset.exists_mem_eq_sup' hne_D hGG.eigenvalues with ⟨k₀, _, hk₀⟩
      have hsch_pow_low : m_max ^ p ≤ schattenNormPow M p := by
        rw [hsch_pow]
        have hk₀_ge : m_max ^ 2 ≤ hGG.eigenvalues k₀ := by rw [← hk₀]; exact hm_sq_le_sup
        have hpow_le : m_max ^ p ≤ (hGG.eigenvalues k₀) ^ (p / 2) := by
          have hm2_p : m_max ^ p = (m_max ^ 2) ^ (p / 2) := by
            rw [← Real.rpow_natCast m_max 2, ← Real.rpow_mul (le_of_lt hm_pos)]
            push_cast; ring_nf
          rw [hm2_p]
          exact Real.rpow_le_rpow (sq_nonneg _) hk₀_ge (div_nonneg (le_of_lt hp_pos) (by norm_num))
        refine le_trans hpow_le ?_
        exact Finset.single_le_sum
          (fun k _ => Real.rpow_nonneg ((isPSD_mul_conjTranspose G).eigenvalues_nonneg k) _)
          (Finset.mem_univ k₀)
      -- Upper bound: `schattenNormPow M p ≤ (((D : ℝ) ^ 2) * m_max) ^ p`
      have hsch_pow_high : schattenNormPow M p ≤ (((D : ℝ) ^ 2) * m_max) ^ p := by
        rw [hsch_pow]
        have hterm_p : ∀ k : Fin D, (hGG.eigenvalues k) ^ (p / 2) ≤ ((D : ℝ) * m_max) ^ p := by
          intro k
          have h1 := Real.rpow_le_rpow ((isPSD_mul_conjTranspose G).eigenvalues_nonneg k)
            (hev_le_Dm k) (div_nonneg (le_of_lt hp_pos) (by norm_num : (0 : ℝ) ≤ 2))
          have h2 : (((D : ℝ) * m_max) ^ 2) ^ (p / 2) = ((D : ℝ) * m_max) ^ p := by
            rw [← Real.rpow_natCast ((D : ℝ) * m_max) 2,
              ← Real.rpow_mul (mul_nonneg (le_of_lt hD_real_pos) (le_of_lt hm_pos))]
            push_cast; ring_nf
          rwa [h2] at h1
        calc
          ∑ k : Fin D, (hGG.eigenvalues k) ^ (p / 2)
              ≤ ∑ _k : Fin D, ((D : ℝ) * m_max) ^ p :=
                Finset.sum_le_sum fun k _ => hterm_p k
          _ = (D : ℝ) * ((D : ℝ) * m_max) ^ p := by simp [Finset.sum_const]
          _ ≤ ((D : ℝ) ^ p) * ((D : ℝ) * m_max) ^ p := by
                have hDp : (D : ℝ) ≤ (D : ℝ) ^ p := by
                  conv_lhs => rw [← Real.rpow_one (D : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_le hD_ge1 hp_ge1
                exact mul_le_mul_of_nonneg_right hDp
                  (Real.rpow_nonneg (mul_nonneg (le_of_lt hD_real_pos) (le_of_lt hm_pos)) _)
          _ = (((D : ℝ) ^ 2) * m_max) ^ p := by
                rw [← Real.mul_rpow (le_of_lt hD_real_pos)
                  (mul_nonneg (le_of_lt hD_real_pos) (le_of_lt hm_pos))]
                congr 1; ring
      -- Raise both sides to `1 / p > 0` to get `m_max ≤ schattenNorm M p ≤ D^2 * m_max`!
      have hsch_low : m_max ≤ schattenNorm M p := by
        unfold schattenNorm
        have h1 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hm_pos p))
          hsch_pow_low (div_nonneg zero_le_one (le_of_lt hp_pos))
        have h2 : (m_max ^ p) ^ (1 / p) = m_max := by
          rw [← Real.rpow_mul (le_of_lt hm_pos), mul_one_div_cancel hp_ne, Real.rpow_one]
        rwa [h2] at h1
      have hsch_high : schattenNorm M p ≤ ((D : ℝ) ^ 2) * m_max := by
        unfold schattenNorm
        have h1 := Real.rpow_le_rpow (schattenNormPow_nonneg M p)
          hsch_pow_high (div_nonneg zero_le_one (le_of_lt hp_pos))
        have hbase_nn : 0 ≤ ((D : ℝ) ^ 2) * m_max :=
          mul_nonneg (sq_nonneg _) (le_of_lt hm_pos)
        have h2 : ((((D : ℝ) ^ 2) * m_max) ^ p) ^ (1 / p) = ((D : ℝ) ^ 2) * m_max := by
          rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hp_ne, Real.rpow_one]
        rwa [h2] at h1
      have hsch_pos : 0 < schattenNorm M p := lt_of_lt_of_le hm_pos hsch_low
      have hlog1 := Real.log_le_log hm_pos hsch_low
      have hlog2 := Real.log_le_log hsch_pos hsch_high
      dsimp [m_max] at hlog1 hlog2
      rw [Real.log_exp] at hlog1
      rw [Real.log_mul (pow_ne_zero 2 (ne_of_gt hD_real_pos)) (ne_of_gt (Real.exp_pos _)),
        Real.log_pow, Real.log_exp] at hlog2
      push_cast at hlog2
      change 0 ≤ S.discreteMomentMin u v - (1 / (n : ℝ)) * (-2 * Real.log (schattenNorm M p)) ∧
        S.discreteMomentMin u v - (1 / (n : ℝ)) * (-2 * Real.log (schattenNorm M p)) ≤
          4 * Real.log (D : ℝ) / (n : ℝ)
      constructor
      · have hm1 := mul_le_mul_of_nonneg_left hlog1
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
        have ha1 : (2 / (n : ℝ)) * (-((n : ℝ) / 2) * S.discreteMomentMin u v) =
            -S.discreteMomentMin u v := by field_simp [hn_ne]
        have ha2 : (1 / (n : ℝ)) * (-2 * Real.log (schattenNorm M p)) =
            -(2 / (n : ℝ)) * Real.log (schattenNorm M p) := by ring
        linarith only [hm1, ha1, ha2]
      · have hm2 := mul_le_mul_of_nonneg_left hlog2
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
        have ha1 : (2 / (n : ℝ)) *
            (2 * Real.log (D : ℝ) + -((n : ℝ) / 2) * S.discreteMomentMin u v) =
            4 * Real.log (D : ℝ) / (n : ℝ) - S.discreteMomentMin u v := by
          field_simp [hn_ne]; ring
        have ha2 : (1 / (n : ℝ)) * (-2 * Real.log (schattenNorm M p)) =
            -(2 / (n : ℝ)) * Real.log (schattenNorm M p) := by ring
        linarith only [hm2, ha1, ha2]



/-! ## 3. Tensor Multiplicativity, Symmetric Compression, and Uniform Limit `U_X` -/

lemma schattenNorm_matTensor {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) (N : Matrix (Fin d₂) (Fin d₂) ℂ)
    {p : ℝ} (_hp : 0 < p) :
    schattenNorm (M ⊗ₘ N) p = schattenNorm M p * schattenNorm N p := by
  unfold schattenNorm
  rw [schattenNormPow_matTensor M N p,
    Real.mul_rpow (schattenNormPow_nonneg M p) (schattenNormPow_nonneg N p)]

lemma opNorm_matTensor {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) (N : Matrix (Fin d₂) (Fin d₂) ℂ) :
    opNorm (M ⊗ₘ N) = opNorm M * opNorm N := by
  let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
  let hNN : (N * Nᴴ).IsHermitian := (isPSD_mul_conjTranspose N).1
  let UM : Matrix (Fin d₁) (Fin d₁) ℂ := hMM.eigenvectorUnitary
  let UN : Matrix (Fin d₂) (Fin d₂) ℂ := hNN.eigenvectorUnitary
  have hUM : UMᴴ * UM = 1 := unitary_conjTranspose_mul hMM.eigenvectorUnitary
  have hUMM : UM * UMᴴ = 1 := unitary_mul_conjTranspose hMM.eigenvectorUnitary
  have hUN : UNᴴ * UN = 1 := unitary_conjTranspose_mul hNN.eigenvectorUnitary
  have hUNN : UN * UNᴴ = 1 := unitary_mul_conjTranspose hNN.eigenvectorUnitary
  let W : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := UM ⊗ₘ UN
  have hWU : Wᴴ * W = 1 := by
    dsimp [W]; rw [matTensor_conjTranspose, matTensor_mul, hUM, hUN, matTensor_one]
  have hWUU : W * Wᴴ = 1 := by
    dsimp [W]; rw [matTensor_conjTranspose, matTensor_mul, hUMM, hUNN, matTensor_one]
  let e := finProdFinEquiv (m := d₁) (n := d₂)
  let μ : Fin (d₁ * d₂) → ℝ :=
    fun q => hMM.eigenvalues (e.symm q).1 * hNN.eigenvalues (e.symm q).2
  have hμ_nn : ∀ q, 0 ≤ μ q := fun q =>
    mul_nonneg ((isPSD_mul_conjTranspose M).eigenvalues_nonneg _)
      ((isPSD_mul_conjTranspose N).eigenvalues_nonneg _)
  have hdiag : (M ⊗ₘ N) * (M ⊗ₘ N)ᴴ =
      W * Matrix.diagonal (fun q => (μ q : ℂ)) * Wᴴ := by
    rw [matTensor_conjTranspose, matTensor_mul]
    have hsM := isHermitian_spectral_eq hMM
    have hsN := isHermitian_spectral_eq hNN
    conv_lhs => rw [hsM, hsN]
    change ((UM * Matrix.diagonal (fun i => (hMM.eigenvalues i : ℂ)) * UMᴴ) ⊗ₘ
        (UN * Matrix.diagonal (fun j => (hNN.eigenvalues j : ℂ)) * UNᴴ)) = _
    rw [← matTensor_mul, ← matTensor_mul, matTensor_diagonal, ← matTensor_conjTranspose]
    congr 2; ext q; simp [μ, e]
  have hd₁₂ : 0 < d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hsq₁₂ := opNorm_sq_eq_of_unitary_diag hd₁₂ (M ⊗ₘ N) hWU hWUU μ hμ_nn hdiag
  have hsq₁ := opNorm_sq_eq_of_unitary_diag hd₁ M hUM hUMM hMM.eigenvalues
    (fun i => (isPSD_mul_conjTranspose M).eigenvalues_nonneg i) (isHermitian_spectral_eq hMM)
  have hsq₂ := opNorm_sq_eq_of_unitary_diag hd₂ N hUN hUNN hNN.eigenvalues
    (fun j => (isPSD_mul_conjTranspose N).eigenvalues_nonneg j) (isHermitian_spectral_eq hNN)
  have hne₁ : (Finset.univ : Finset (Fin d₁)).Nonempty := ⟨⟨0, hd₁⟩, Finset.mem_univ _⟩
  have hne₂ : (Finset.univ : Finset (Fin d₂)).Nonempty := ⟨⟨0, hd₂⟩, Finset.mem_univ _⟩
  have hne₁₂ : (Finset.univ : Finset (Fin (d₁ * d₂))).Nonempty := ⟨⟨0, hd₁₂⟩, Finset.mem_univ _⟩
  have hsup_prod : Finset.univ.sup' hne₁₂ μ =
      (Finset.univ.sup' hne₁ hMM.eigenvalues) * (Finset.univ.sup' hne₂ hNN.eigenvalues) := by
    apply le_antisymm
    · refine Finset.sup'_le hne₁₂ _ fun q _ => ?_
      exact mul_le_mul
        (Finset.le_sup' hMM.eigenvalues (Finset.mem_univ (e.symm q).1))
        (Finset.le_sup' hNN.eigenvalues (Finset.mem_univ (e.symm q).2))
        ((isPSD_mul_conjTranspose N).eigenvalues_nonneg _)
        (le_trans ((isPSD_mul_conjTranspose M).eigenvalues_nonneg ⟨0, hd₁⟩)
          (Finset.le_sup' hMM.eigenvalues (Finset.mem_univ ⟨0, hd₁⟩)))
    · rcases Finset.exists_mem_eq_sup' hne₁ hMM.eigenvalues with ⟨i₀, _, hi₀⟩
      rcases Finset.exists_mem_eq_sup' hne₂ hNN.eigenvalues with ⟨j₀, _, hj₀⟩
      rw [hi₀, hj₀]
      let q₀ : Fin (d₁ * d₂) := e (i₀, j₀)
      have hq₀ : μ q₀ = hMM.eigenvalues i₀ * hNN.eigenvalues j₀ := by
        dsimp [μ, q₀]; simp
      rw [← hq₀]
      exact Finset.le_sup' μ (Finset.mem_univ q₀)
  have hsq_eq : (opNorm (M ⊗ₘ N)) ^ 2 = (opNorm M * opNorm N) ^ 2 := by
    rw [hsq₁₂, hsup_prod, mul_pow, ← hsq₁, ← hsq₂]
  have hrt := congrArg Real.sqrt hsq_eq
  rwa [Real.sqrt_sq (opNorm_nonneg _),
    Real.sqrt_sq (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))] at hrt

lemma isPSD_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) :
    ∀ n : ℕ, IsPSD (matTensorPow A n)
  | 0 => isPSD_one 1
  | n + 1 => (isPSD_matTensorPow hA n).matTensor hA

lemma isDensityMatrix_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsDensityMatrix A) (n : ℕ) :
    IsDensityMatrix (matTensorPow A n) := by
  refine ⟨isPSD_matTensorPow hA.1 n, ?_⟩
  rw [matTensorPow_trace, hA.2, one_pow]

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

lemma trace_mul_psd_eq_ofReal_re {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) :
    Matrix.trace (A * B) = ((Matrix.trace (A * B)).re : ℂ) := by
  have hsqA_H : (psdSqrt A)ᴴ = psdSqrt A := (isPSD_matPosRpow hA.1 (1 / 2)).1.eq
  have hsqB_H : (psdSqrt B)ᴴ = psdSqrt B := (isPSD_matPosRpow hB.1 (1 / 2)).1.eq
  let T : Matrix (Fin d) (Fin d) ℂ := psdSqrt A * psdSqrt B
  have htr_eq : Matrix.trace (A * B) = Matrix.trace (T * Tᴴ) := by
    dsimp [T]
    rw [conjTranspose_mul, hsqA_H, hsqB_H]
    calc
      Matrix.trace (A * B)
          = Matrix.trace ((psdSqrt A * psdSqrt A) * (psdSqrt B * psdSqrt B)) := by
              rw [psdSqrt_mul_self hA, psdSqrt_mul_self hB]
      _ = Matrix.trace (psdSqrt A * (psdSqrt B * psdSqrt B * psdSqrt A)) := by
            have hc := Matrix.trace_mul_comm (psdSqrt A)
              (psdSqrt A * (psdSqrt B * psdSqrt B))
            simpa [Matrix.mul_assoc] using hc
      _ = Matrix.trace (psdSqrt A * psdSqrt B * (psdSqrt B * psdSqrt A)) := by
            simp [Matrix.mul_assoc]
  apply Complex.ext
  · simp
  · rw [htr_eq, Complex.ofReal_im]
    exact isHermitian_trace_im_zero (isPSD_mul_conjTranspose T).1

lemma trace_mul_matTensorPow_pos {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hpos : 0 < (Matrix.trace (A * B)).re) (n : ℕ) :
    0 < (Matrix.trace (matTensorPow A n * matTensorPow B n)).re := by
  rw [matTensorPow_mul, matTensorPow_trace, trace_mul_psd_eq_ofReal_re hA hB,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos hpos n

lemma schattenNormPow_pos_of_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ≠ 0) {p : ℝ} (_hp : 0 < p) :
    0 < schattenNormPow M p := by
  by_contra hnp
  have hz : schattenNormPow M p = 0 := le_antisymm (not_lt.mp hnp) (schattenNormPow_nonneg M p)
  unfold schattenNormPow at hz
  let hMM : (M * Mᴴ).IsHermitian := (isPSD_mul_conjTranspose M).1
  have hall0 : ∀ i : Fin d, hMM.eigenvalues i = 0 := by
    intro i
    have hnn := (isPSD_mul_conjTranspose M).eigenvalues_nonneg i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Real.rpow_nonneg (le_max_right _ _) _)).mp hz i (Finset.mem_univ i)
    rw [max_eq_left hnn] at hi0
    by_contra hne0
    have hpos_ev : 0 < hMM.eigenvalues i := lt_of_le_of_ne hnn (Ne.symm hne0)
    have hrp_pos : 0 < (hMM.eigenvalues i) ^ (p / 2) := Real.rpow_pos_of_pos hpos_ev _
    linarith only [hi0, hrp_pos]
  have htr0 : (Matrix.trace (M * Mᴴ)).re = 0 := by
    let U : Matrix (Fin d) (Fin d) ℂ := hMM.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hMM.eigenvectorUnitary
    conv_lhs => rw [isHermitian_spectral_eq hMM]
    rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, hall0]
  exact hM (matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr0)

lemma matPosRpow_mul_ne_zero_of_trace_mul_pos {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hpos : 0 < (Matrix.trace (A * B)).re) (s t : ℝ) :
    matPosRpow A s * matPosRpow B t ≠ 0 := by
  intro h0
  have hsupp_ne := (trace_mul_re_pos_iff_supportProj_mul_ne_zero hA hB).mp hpos
  apply hsupp_ne
  unfold supportProj
  have hAs : matPosRpow A 0 = matPosRpow A (-s) * matPosRpow A s := by
    rw [matPosRpow_mul_matPosRpow hA.1, neg_add_cancel]
  have hBt : matPosRpow B 0 = matPosRpow B t * matPosRpow B (-t) := by
    rw [matPosRpow_mul_matPosRpow hB.1, add_neg_cancel]
  rw [hAs, hBt]
  calc
    (matPosRpow A (-s) * matPosRpow A s) * (matPosRpow B t * matPosRpow B (-t))
        = matPosRpow A (-s) * (matPosRpow A s * matPosRpow B t) * matPosRpow B (-t) := by
          simp [Matrix.mul_assoc]
    _ = 0 := by rw [h0]; simp

lemma pairLogMoment_matTensor {d₁ d₂ : ℕ}
    {A₁ B₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {A₂ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA₁ : IsPSD A₁) (hB₁ : IsPSD B₁) (hpos₁ : 0 < (Matrix.trace (A₁ * B₁)).re)
    (hA₂ : IsPSD A₂) (hB₂ : IsPSD B₂) (hpos₂ : 0 < (Matrix.trace (A₂ * B₂)).re)
    (u v : ℝ) :
    pairLogMoment (A₁ ⊗ₘ A₂) (B₁ ⊗ₘ B₂) u v =
      pairLogMoment A₁ B₁ u v + pairLogMoment A₂ B₂ u v := by
  have hd₁ : 0 < d₁ := by
    by_contra h0
    have hd0 : d₁ = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have hM0 : A₁ * B₁ = 0 := Matrix.ext fun i => Fin.elim0 i
    rw [hM0, trace_zero, Complex.zero_re] at hpos₁
    linarith
  have hd₂ : 0 < d₂ := by
    by_contra h0
    have hd0 : d₂ = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have hM0 : A₂ * B₂ = 0 := Matrix.ext fun i => Fin.elim0 i
    rw [hM0, trace_zero, Complex.zero_re] at hpos₂
    linarith
  unfold pairLogMoment
  by_cases huv : u + v ≤ 0
  · simp only [huv, ↓reduceIte]
    unfold supportProj
    rw [matPosRpow_matTensor hA₁ hA₂ 0, matPosRpow_matTensor hB₁ hB₂ 0,
      matTensor_mul, opNorm_matTensor hd₁ hd₂]
    have hne₁ := (trace_mul_re_pos_iff_supportProj_mul_ne_zero hA₁ hB₁).mp hpos₁
    have hne₂ := (trace_mul_re_pos_iff_supportProj_mul_ne_zero hA₂ hB₂).mp hpos₂
    have hop₁ : 0 < opNorm (matPosRpow A₁ 0 * matPosRpow B₁ 0) :=
      opNorm_pos_iff_ne_zero.mpr hne₁
    have hop₂ : 0 < opNorm (matPosRpow A₂ 0 * matPosRpow B₂ 0) :=
      opNorm_pos_iff_ne_zero.mpr hne₂
    rw [Real.log_mul (ne_of_gt hop₁) (ne_of_gt hop₂)]
    ring
  · simp only [huv, ↓reduceIte]
    have huv_pos : 0 < u + v := lt_of_not_ge huv
    have hp_pos : 0 < 2 / (u + v) := div_pos (by norm_num) huv_pos
    rw [matPosRpow_matTensor hA₁ hA₂ (u / 2), matPosRpow_matTensor hB₁ hB₂ (v / 2),
      matTensor_mul, schattenNorm_matTensor _ _ hp_pos]
    have hpow₁ : 0 < schattenNormPow (matPosRpow A₁ (u / 2) * matPosRpow B₁ (v / 2)) (2 / (u + v)) :=
      schattenNormPow_pos_of_ne_zero (matPosRpow_mul_ne_zero_of_trace_mul_pos hA₁ hB₁ hpos₁ _ _) hp_pos
    have hpow₂ : 0 < schattenNormPow (matPosRpow A₂ (u / 2) * matPosRpow B₂ (v / 2)) (2 / (u + v)) :=
      schattenNormPow_pos_of_ne_zero (matPosRpow_mul_ne_zero_of_trace_mul_pos hA₂ hB₂ hpos₂ _ _) hp_pos
    have hs₁ : 0 < schattenNorm (matPosRpow A₁ (u / 2) * matPosRpow B₁ (v / 2)) (2 / (u + v)) :=
      Real.rpow_pos_of_pos hpow₁ _
    have hs₂ : 0 < schattenNorm (matPosRpow A₂ (u / 2) * matPosRpow B₂ (v / 2)) (2 / (u + v)) :=
      Real.rpow_pos_of_pos hpow₂ _
    rw [Real.log_mul (ne_of_gt hs₁) (ne_of_gt hs₂)]
    ring

lemma pairLogMoment_one_fin1 (u v : ℝ) :
    pairLogMoment (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) u v = 0 := by
  have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) *
        Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
    ext i j; fin_cases i; fin_cases j; simp
  have hU1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * 1 = 1 := by simp
  have hUU1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1ᴴ = 1 := by simp
  have hrpow1 : ∀ s : ℝ, matPosRpow (1 : Matrix (Fin 1) (Fin 1) ℂ) s = 1 := by
    intro s
    rw [matPosRpow_eq_of_unitary_diag isHermitian_one hU1 hUU1 (fun _ => 1) h1_diag s]
    ext i j; fin_cases i; fin_cases j; simp
  unfold pairLogMoment
  by_cases huv : u + v ≤ 0
  · simp only [huv, ↓reduceIte, supportProj, hrpow1, Matrix.mul_one]
    have hop1 : opNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      have hsq := opNorm_sq_eq_of_unitary_diag Nat.zero_lt_one (1 : Matrix (Fin 1) (Fin 1) ℂ)
        hU1 hUU1 (fun _ => 1) (fun _ => zero_le_one) (by simp)
      have hsup1 : Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩
          (fun _ : Fin 1 => (1 : ℝ)) = 1 := by simp
      rw [hsup1] at hsq
      have hrt := congrArg Real.sqrt hsq
      simpa [Real.sqrt_sq (opNorm_nonneg _)] using hrt
    rw [hop1, Real.log_one, mul_zero]
  · simp only [huv, ↓reduceIte, hrpow1, Matrix.mul_one]
    have hsch1 : schattenNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) (2 / (u + v)) = 1 := by
      unfold schattenNorm
      rw [schattenNormPow_eq_of_unitary_diag (1 : Matrix (Fin 1) (Fin 1) ℂ)
        hU1 hUU1 (fun _ => 1) (fun _ => zero_le_one) (by simp)]
      simp
    rw [hsch1, Real.log_one, mul_zero]

lemma pairLogMoment_matTensorPow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hpos : 0 < (Matrix.trace (A * B)).re)
    (n : ℕ) (u v : ℝ) :
    pairLogMoment (matTensorPow A n) (matTensorPow B n) u v =
      (n : ℝ) * pairLogMoment A B u v := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact pairLogMoment_one_fin1 u v
  | succ n ih =>
    change pairLogMoment (matTensorPow A n ⊗ₘ A) (matTensorPow B n ⊗ₘ B) u v = _
    rw [pairLogMoment_matTensor (isPSD_matTensorPow hA n) (isPSD_matTensorPow hB n)
      (trace_mul_matTensorPow_pos hA hB hpos n) hA hB hpos, ih]
    push_cast; ring

lemma rootFidelity_one_fin1 :
    rootFidelity (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  rw [rootFidelity_eq_schattenNorm_one (isPSD_one 1) (isPSD_one 1)]
  have hsq1 : psdSqrt (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) *
          Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
      ext i j; fin_cases i; fin_cases j; simp
    unfold psdSqrt
    rw [matPosRpow_eq_of_unitary_diag isHermitian_one (by simp) (by simp)
      (fun _ => 1) h1_diag (1 / 2)]
    ext i j; fin_cases i; fin_cases j; simp
  rw [hsq1, Matrix.mul_one]
  have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) *
        Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [schattenNormPow_eq_of_unitary_diag (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (by simp) (by simp) (fun _ => 1) (fun _ => zero_le_one) h1_diag 1]
  simp

lemma rootFidelity_matTensorPow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (n : ℕ) :
    rootFidelity (matTensorPow A n) (matTensorPow B n) = (rootFidelity A B) ^ n := by
  induction n with
  | zero =>
    rw [_root_.pow_zero (rootFidelity A B)]
    exact rootFidelity_one_fin1
  | succ n ih =>
    change rootFidelity (matTensorPow A n ⊗ₘ A) (matTensorPow B n ⊗ₘ B) = _
    rw [rootFidelity_matTensor (isPSD_matTensorPow hA n) (isPSD_matTensorPow hB n) hA hB,
      ih, pow_succ]

lemma rootFidelity_pos_of_trace_mul_pos {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hpos : 0 < (Matrix.trace (A * B)).re) :
    0 < rootFidelity A B := by
  rw [rootFidelity_eq_schattenNorm_one hA hB]
  exact schattenNormPow_pos_of_ne_zero
    (matPosRpow_mul_ne_zero_of_trace_mul_pos hA hB hpos (1 / 2) (1 / 2)) zero_lt_one

/-- Finite-sample (`n`-block) joint-exponent potential `U_{X, n}(x, y)` of a binary experiment `X`. -/
def finiteJointExponentPotential {d : ℕ} (X : Experiment 2 d) (n : ℕ) (x y : ℝ) : ℝ :=
  blockJointExponentPotential n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y

/-- Two-parameter spectral log-moment `g_X(u, v)` of a binary experiment `X`. -/
def spectralLogMoment {d : ℕ} (X : Experiment 2 d) (u v : ℝ) : ℝ :=
  pairLogMoment (X 0) (X 1) u v

/-- Asymptotic joint-exponent fidelity potential `U_X(x, y) = inf_{n ≥ 1} U_{X, n}(x, y)`. -/
def jointExponentPotential {d : ℕ} (X : Experiment 2 d) (x y : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = finiteJointExponentPotential X n x y }

lemma binary_nonorth_trace_pos {d : ℕ} {X : Experiment 2 d}
    (hno : IsPairwiseNonOrthogonal X) :
    0 < (Matrix.trace (X 0 * X 1)).re :=
  hno.2.2 0 1

/-- Tensor-product additivity of the two-parameter spectral log-moment `g_X(u, v)`. -/
theorem spectralLogMoment_expTensor {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (hY : IsValidExperiment Y) (hY_no : IsPairwiseNonOrthogonal Y)
    (u v : ℝ) :
    spectralLogMoment (expTensor X Y) u v =
      spectralLogMoment X u v + spectralLogMoment Y u v :=
  pairLogMoment_matTensor (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) (hY 0).1 (hY 1).1 (hY_no.2.2 0 1) u v

/-- **Polynomial-Dimension Symmetric Compression Spectral Overlap Sandwiches (Equations (2) & (3))**
    for `n`-fold tensor powers `(X_0^{⊗ n}, X_1^{⊗ n})` of any valid non-orthogonal binary
    quantum experiment `X : Experiment 2 d` (`n ≥ 1`). -/
theorem experiment_compressed_spectral_sandwiches {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (D_n : ℕ) (A_n B_n : Matrix (Fin D_n) (Fin D_n) ℂ)
      (S : SpectralOverlapData D_n n A_n B_n),
      1 ≤ D_n ∧ D_n ≤ (n + 1) ^ (d ^ 2) ∧
      IsDensityMatrix A_n ∧ IsDensityMatrix B_n ∧
      (∀ x y : ℝ,
        S.discreteEnvelope x y - 4 * Real.log (D_n : ℝ) / (n : ℝ) ≤
          finiteJointExponentPotential X n x y ∧
        finiteJointExponentPotential X n x y ≤ S.discreteEnvelope x y) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        0 ≤ S.discreteMomentMin u v - spectralLogMoment X u v ∧
        S.discreteMomentMin u v - spectralLogMoment X u v ≤
          4 * Real.log (D_n : ℝ) / (n : ℝ)) := by
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have hM0 : X 0 = 0 := Matrix.ext fun i => Fin.elim0 i
    have htr := (hX 0).2
    rw [hM0, trace_zero] at htr
    exact zero_ne_one htr
  rcases exists_symmetric_tensorPow_compression d n hd with ⟨C, hCD⟩
  let A_big := matTensorPow (X 0) n
  let B_big := matTensorPow (X 1) n
  have hA_big_mem : A_big ∈ symSubalg d n := matTensorPow_mem_symSubalg (X 0) n
  have hB_big_mem : B_big ∈ symSubalg d n := matTensorPow_mem_symSubalg (X 1) n
  have hA_big_dens : IsDensityMatrix A_big := isDensityMatrix_matTensorPow (hX 0) n
  have hB_big_dens : IsDensityMatrix B_big := isDensityMatrix_matTensorPow (hX 1) n
  have hbig_no : 0 < (Matrix.trace (A_big * B_big)).re :=
    trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n
  let A_n := C.compress.apply A_big
  let B_n := C.compress.apply B_big
  have hA_n_dens : IsDensityMatrix A_n := C.compress.map_density hA_big_dens
  have hB_n_dens : IsDensityMatrix B_n := C.compress.map_density hB_big_dens
  have hAnBn_no : 0 < (Matrix.trace (A_n * B_n)).re := by
    rw [trace_mul_re_pos_iff_supportProj_mul_ne_zero hA_n_dens.1 hB_n_dens.1,
      ← opNorm_pos_iff_ne_zero,
      C.preserve_origin_opNorm hA_big_mem hB_big_mem hA_big_dens.1 hB_big_dens.1,
      opNorm_pos_iff_ne_zero,
      ← trace_mul_re_pos_iff_supportProj_mul_ne_zero hA_big_dens.1 hB_big_dens.1]
    exact hbig_no
  rcases exists_spectralOverlapData_and_sandwiches hn hA_n_dens hB_n_dens hAnBn_no with
    ⟨S, hsand_U, hsand_g⟩
  have hU_eq : ∀ x y : ℝ, blockJointExponentPotential n A_n B_n x y =
      finiteJointExponentPotential X n x y := fun x y =>
    blockJointExponentPotential_eq_of_round_trip C.compress C.recover n
      hA_big_dens.1 hB_big_dens.1 (C.round_trip A_big hA_big_mem)
      (C.round_trip B_big hB_big_mem) x y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hg_eq : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (1 / (n : ℝ)) * pairLogMoment A_n B_n u v = spectralLogMoment X u v := by
    intro u v hu0 hv0
    have hpow_g : pairLogMoment A_big B_big u v = (n : ℝ) * spectralLogMoment X u v :=
      pairLogMoment_matTensorPow (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n u v
    have hcomp_g : pairLogMoment A_n B_n u v = pairLogMoment A_big B_big u v := by
      unfold pairLogMoment
      by_cases huv : u + v ≤ 0
      · simp only [huv, ↓reduceIte]
        rw [C.preserve_origin_opNorm hA_big_mem hB_big_mem hA_big_dens.1 hB_big_dens.1]
      · simp only [huv, ↓reduceIte]
        have huv_pos : 0 < u + v := lt_of_not_ge huv
        unfold schattenNorm
        rw [C.preserve_schatten hA_big_mem hB_big_mem hA_big_dens.1 hB_big_dens.1 hu0 hv0 huv_pos]
    rw [hcomp_g, hpow_g]
    field_simp [hn_ne]
  refine ⟨C.D, A_n, B_n, S, Nat.succ_le_of_lt C.hD_pos, hCD, hA_n_dens, hB_n_dens, ?_, ?_⟩
  · intro x y
    have h := hsand_U x y
    rwa [hU_eq x y] at h
  · intro u v hu0 hu1 hv0 hv1
    have h := hsand_g u v hu0 hu1 hv0 hv1
    rwa [hg_eq u v hu0 hv0] at h

/-! ### 3B. Monotonicity, `1`-Lipschitzness, Joint Subadditivity, and Saturation of `U_{X, n}` -/

lemma blockMaxRootFidelity_pos {D : ℕ} (n : ℕ) {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (hno : 0 < (Matrix.trace (A * B)).re) (x y : ℝ) :
    0 < blockMaxRootFidelity n A B x y := by
  let c₁ : ℝ := min 1 (Real.exp ((n : ℝ) * x))
  let c₂ : ℝ := min 1 (Real.exp ((n : ℝ) * y))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (Real.exp_pos _)
  have hc₂_pos : 0 < c₂ := lt_min zero_lt_one (Real.exp_pos _)
  let P : Matrix (Fin D) (Fin D) ℂ := (c₁ : ℂ) • A
  let Q : Matrix (Fin D) (Fin D) ℂ := (c₂ : ℂ) • B
  have hfeas : JointExponentFeasible n A B x y P Q := by
    refine ⟨hA.1.smul_real (le_of_lt hc₁_pos), hB.1.smul_real (le_of_lt hc₂_pos), ?_, ?_, ?_, ?_⟩
    · unfold LoewnerLE
      change IsPSD (((Real.exp ((n : ℝ) * x) : ℝ) : ℂ) • A - (c₁ : ℂ) • A)
      rw [← sub_smul, ← Complex.ofReal_sub]
      exact hA.1.smul_real (sub_nonneg.mpr (min_le_right _ _))
    · unfold LoewnerLE
      change IsPSD (((Real.exp ((n : ℝ) * y) : ℝ) : ℂ) • B - (c₂ : ℂ) • B)
      rw [← sub_smul, ← Complex.ofReal_sub]
      exact hB.1.smul_real (sub_nonneg.mpr (min_le_right _ _))
    · change (Matrix.trace ((c₁ : ℂ) • A)).re ≤ 1
      rw [trace_smul, hA.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact min_le_left _ _
    · change (Matrix.trace ((c₂ : ℂ) • B)).re ≤ 1
      rw [trace_smul, hB.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact min_le_left _ _
  have hfid_pos : 0 < rootFidelity P Q := by
    change 0 < rootFidelity ((c₁ : ℂ) • A) ((c₂ : ℂ) • B)
    rw [rootFidelity_smul_real (le_of_lt hc₁_pos) (le_of_lt hc₂_pos) hA.1 hB.1]
    exact mul_pos (Real.sqrt_pos.mpr (mul_pos hc₁_pos hc₂_pos))
      (rootFidelity_pos_of_trace_mul_pos hA.1 hB.1 hno)
  exact lt_of_lt_of_le hfid_pos (le_blockMaxRootFidelity hfeas)

lemma finiteJointExponentPotential_nonneg {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    0 ≤ finiteJointExponentPotential X n x y := by
  unfold finiteJointExponentPotential blockJointExponentPotential
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hA := isDensityMatrix_matTensorPow (hX 0) n
  have hB := isDensityMatrix_matTensorPow (hX 1) n
  have hpos := blockMaxRootFidelity_pos n hA hB
    (trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n) x y
  have hle1 := blockMaxRootFidelity_le_one n hA.1 hB.1 x y
  have hlog : Real.log (blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y) ≤ 0 := by
    rw [← Real.log_one]; exact Real.log_le_log hpos hle1
  have h2n : 0 ≤ 2 / (n : ℝ) := div_nonneg (by norm_num) (le_of_lt hn_pos)
  nlinarith only [hlog, h2n]

lemma finiteJointExponentPotential_antitone {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    finiteJointExponentPotential X n x₂ y₂ ≤ finiteJointExponentPotential X n x₁ y₁ := by
  unfold finiteJointExponentPotential blockJointExponentPotential
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hA := isDensityMatrix_matTensorPow (hX 0) n
  have hB := isDensityMatrix_matTensorPow (hX 1) n
  have hpos₁ := blockMaxRootFidelity_pos n hA hB
    (trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n) x₁ y₁
  have hfid_mono : blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x₁ y₁ ≤
      blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x₂ y₂ := by
    refine blockMaxRootFidelity_le_of_forall hA.1 hB.1 fun P Q hfeas => ?_
    refine le_blockMaxRootFidelity ⟨hfeas.1, hfeas.2.1, ?_, ?_, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩
    · refine hfeas.2.2.1.trans ?_
      unfold LoewnerLE
      rw [← sub_smul, ← Complex.ofReal_sub]
      exact hA.1.smul_real (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx (le_of_lt hn_pos))))
    · refine hfeas.2.2.2.1.trans ?_
      unfold LoewnerLE
      rw [← sub_smul, ← Complex.ofReal_sub]
      exact hB.1.smul_real (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy (le_of_lt hn_pos))))
  have hlog := Real.log_le_log hpos₁ hfid_mono
  have h2n : 0 ≤ 2 / (n : ℝ) := div_nonneg (by norm_num) (le_of_lt hn_pos)
  nlinarith only [hlog, h2n]

lemma finiteJointExponentPotential_shift_lower {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    finiteJointExponentPotential X n x y - (δ₁ + δ₂) ≤
      finiteJointExponentPotential X n (x + δ₁) (y + δ₂) := by
  unfold finiteJointExponentPotential blockJointExponentPotential
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hA := isDensityMatrix_matTensorPow (hX 0) n
  have hB := isDensityMatrix_matTensorPow (hX 1) n
  have hno_n := trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n
  have hpos₁ := blockMaxRootFidelity_pos n hA hB hno_n x y
  have hpos₂ := blockMaxRootFidelity_pos n hA hB hno_n (x + δ₁) (y + δ₂)
  have hfid_scale : blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n)
      (x + δ₁) (y + δ₂) ≤
      Real.exp (((n : ℝ) / 2) * (δ₁ + δ₂)) *
        blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y := by
    refine blockMaxRootFidelity_le_of_forall hA.1 hB.1 fun P Q hfeas => ?_
    let s₁ : ℝ := Real.exp (-(n : ℝ) * δ₁)
    let s₂ : ℝ := Real.exp (-(n : ℝ) * δ₂)
    have hs₁_pos : 0 < s₁ := Real.exp_pos _
    have hs₂_pos : 0 < s₂ := Real.exp_pos _
    have hs₁_le1 : s₁ ≤ 1 := by
      dsimp [s₁]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith only [hn_pos, hδ₁])
    have hs₂_le1 : s₂ ≤ 1 := by
      dsimp [s₂]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith only [hn_pos, hδ₂])
    let P' := (s₁ : ℂ) • P
    let Q' := (s₂ : ℂ) • Q
    have hfeas' : JointExponentFeasible n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y P' Q' := by
      refine ⟨hfeas.1.smul_real (le_of_lt hs₁_pos), hfeas.2.1.smul_real (le_of_lt hs₂_pos),
        ?_, ?_, ?_, ?_⟩
      · have hsm := hfeas.2.2.1.smul_real (le_of_lt hs₁_pos)
        unfold LoewnerLE at hsm ⊢
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul] at hsm
        have hexp1 : s₁ * Real.exp ((n : ℝ) * (x + δ₁)) = Real.exp ((n : ℝ) * x) := by
          dsimp [s₁]; rw [← Real.exp_add]; congr 1; ring
        rwa [hexp1] at hsm
      · have hsm := hfeas.2.2.2.1.smul_real (le_of_lt hs₂_pos)
        unfold LoewnerLE at hsm ⊢
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul] at hsm
        have hexp2 : s₂ * Real.exp ((n : ℝ) * (y + δ₂)) = Real.exp ((n : ℝ) * y) := by
          dsimp [s₂]; rw [← Real.exp_add]; congr 1; ring
        rwa [hexp2] at hsm
      · change (Matrix.trace ((s₁ : ℂ) • P)).re ≤ 1
        rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        nlinarith only [hs₁_pos, hs₁_le1, hfeas.1.trace_re_nonneg, hfeas.2.2.2.2.1]
      · change (Matrix.trace ((s₂ : ℂ) • Q)).re ≤ 1
        rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        nlinarith only [hs₂_pos, hs₂_le1, hfeas.2.1.trace_re_nonneg, hfeas.2.2.2.2.2]
    have hle := le_blockMaxRootFidelity hfeas'
    change rootFidelity ((s₁ : ℂ) • P) ((s₂ : ℂ) • Q) ≤ _ at hle
    rw [rootFidelity_smul_real (le_of_lt hs₁_pos) (le_of_lt hs₂_pos) hfeas.1 hfeas.2.1] at hle
    have hrt : Real.sqrt (s₁ * s₂) = Real.exp (-((n : ℝ) / 2) * (δ₁ + δ₂)) := by
      have h2 : (Real.exp (-((n : ℝ) / 2) * (δ₁ + δ₂))) ^ 2 = s₁ * s₂ := by
        dsimp [s₁, s₂]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← h2, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    rw [hrt] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (((n : ℝ) / 2) * (δ₁ + δ₂))))
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have h0 : ((n : ℝ) / 2) * (δ₁ + δ₂) + -((n : ℝ) / 2) * (δ₁ + δ₂) = 0 := by ring
    rwa [h0, Real.exp_zero, one_mul] at hmul
  have hlog := Real.log_le_log hpos₂ hfid_scale
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hpos₁), Real.log_exp] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hn_pos))
  have halg : (2 / (n : ℝ)) *
      (((n : ℝ) / 2) * (δ₁ + δ₂) +
        Real.log (blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y)) =
      (δ₁ + δ₂) + (2 / (n : ℝ)) *
        Real.log (blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y) := by
    field_simp [hn_ne]
  linarith only [hm, halg]

lemma finiteJointExponentPotential_lipschitz {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) (x₁ y₁ x₂ y₂ : ℝ) :
    |finiteJointExponentPotential X n x₁ y₁ - finiteJointExponentPotential X n x₂ y₂| ≤
      |x₁ - x₂| + |y₁ - y₂| := by
  let xm := min x₁ x₂
  let ym := min y₁ y₂
  have h1_le : finiteJointExponentPotential X n x₁ y₁ ≤ finiteJointExponentPotential X n xm ym :=
    finiteJointExponentPotential_antitone hX hX_no hn (min_le_left _ _) (min_le_left _ _)
  have h2_le : finiteJointExponentPotential X n x₂ y₂ ≤ finiteJointExponentPotential X n xm ym :=
    finiteJointExponentPotential_antitone hX hX_no hn (min_le_right _ _) (min_le_right _ _)
  have h1_ge : finiteJointExponentPotential X n xm ym - ((x₁ - xm) + (y₁ - ym)) ≤
      finiteJointExponentPotential X n x₁ y₁ := by
    have h := finiteJointExponentPotential_shift_lower hX hX_no hn xm ym
      (sub_nonneg.mpr (min_le_left x₁ x₂)) (sub_nonneg.mpr (min_le_left y₁ y₂))
    rwa [add_sub_cancel, add_sub_cancel] at h
  have h2_ge : finiteJointExponentPotential X n xm ym - ((x₂ - xm) + (y₂ - ym)) ≤
      finiteJointExponentPotential X n x₂ y₂ := by
    have h := finiteJointExponentPotential_shift_lower hX hX_no hn xm ym
      (sub_nonneg.mpr (min_le_right x₁ x₂)) (sub_nonneg.mpr (min_le_right y₁ y₂))
    rwa [add_sub_cancel, add_sub_cancel] at h
  have hx_abs : (x₁ - xm) + (x₂ - xm) = |x₁ - x₂| := by
    dsimp [xm]
    rcases le_total x₁ x₂ with hle | hge
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  have hy_abs : (y₁ - ym) + (y₂ - ym) = |y₁ - y₂| := by
    dsimp [ym]
    rcases le_total y₁ y₂ with hle | hge
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  have hdx1 : 0 ≤ x₁ - xm := sub_nonneg.mpr (min_le_left _ _)
  have hdx2 : 0 ≤ x₂ - xm := sub_nonneg.mpr (min_le_right _ _)
  have hdy1 : 0 ≤ y₁ - ym := sub_nonneg.mpr (min_le_left _ _)
  have hdy2 : 0 ≤ y₂ - ym := sub_nonneg.mpr (min_le_right _ _)
  rw [abs_le]
  constructor <;> linarith only [h1_le, h2_le, h1_ge, h2_ge, hx_abs, hy_abs, hdx1, hdx2, hdy1, hdy2]

/-- Permutation unitary matrix associated with an index equivalence `e : Fin N₁ ≃ Fin N₂`. -/
def permMat {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  Matrix.of fun i₂ i₁ => if e i₁ = i₂ then 1 else 0

lemma permMat_conjTranspose_mul {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) :
    (permMat e)ᴴ * permMat e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, permMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single (e i)]
    · simp
    · intro k _ hke
      have hne : e i ≠ k := Ne.symm hke
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : e i = k
    · have hjk : e j ≠ k := fun h => hij (e.injective (hik.trans h.symm))
      simp [hik, hjk]
    · simp [hik]

/-- `1`-Kraus unitary `CPTPMap` induced by `e : Fin N₁ ≃ Fin N₂`. -/
def permCPTP {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) : CPTPMap N₁ N₂ where
  r := 1
  K := fun _ => permMat e
  trace_preserving := by simp [permMat_conjTranspose_mul]

lemma permCPTP_apply_entry {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (M : Matrix (Fin N₁) (Fin N₁) ℂ) (i₂ j₂ : Fin N₂) :
    (permCPTP e).apply M i₂ j₂ = M (e.symm i₂) (e.symm j₂) := by
  unfold CPTPMap.apply permCPTP
  simp only [Finset.univ_unique, Finset.sum_singleton]
  simp only [Matrix.mul_apply, conjTranspose_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm j₂)]
  · have hej : e (e.symm j₂) = j₂ := e.apply_symm_apply j₂
    simp only [hej, ↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (e.symm i₂)]
    · have hei : e (e.symm i₂) = i₂ := e.apply_symm_apply i₂
      simp [hei]
    · intro k _ hki
      have hne : e k ≠ i₂ := fun h => hki (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro l _ hlj
    have hne : e l ≠ j₂ := fun h => hlj (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma permCPTP_round_trip {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (M : Matrix (Fin N₁) (Fin N₁) ℂ) :
    (permCPTP e.symm).apply ((permCPTP e).apply M) = M := by
  ext i j
  rw [permCPTP_apply_entry, permCPTP_apply_entry]
  simp

/-- Direct tuple concatenation equivalence `(Fin m → α) × (Fin n → α) ≃ (Fin (m + n) → α)`. -/
def splitTupleEquiv (α : Type*) (m n : ℕ) :
    (Fin m → α) × (Fin n → α) ≃ (Fin (m + n) → α) where
  toFun p k := if h : k.1 < m then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m, by omega⟩
  invFun f := (fun i => f (Fin.castAdd n i), fun j => f (Fin.natAdd m j))
  left_inv p := by
    apply Prod.ext
    · funext i
      dsimp [Fin.castAdd]
      simp [i.2]
    · funext i
      dsimp [Fin.natAdd]
      have hnot : ¬ (m + i.1 < m) := by omega
      simp only [hnot, ↓reduceDIte]
      apply congrArg p.2
      apply Fin.ext
      dsimp; omega
  right_inv f := by
    funext k
    dsimp
    by_cases hk : k.1 < m
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      apply congrArg f
      apply Fin.ext
      dsimp [Fin.natAdd]; omega

/-- Canonical index equivalence `Fin (d ^ m * d ^ n) ≃ Fin (d ^ (m + n))` intertwining
    `matTensorPow A m ⊗ₘ matTensorPow A n` with `matTensorPow A (m + n)`. -/
def tensorPowAddEquiv (d m n : ℕ) : Fin (d ^ m * d ^ n) ≃ Fin (d ^ (m + n)) :=
  finProdFinEquiv.symm.trans
    ((((tupleEquivPow d m).prodCongr (tupleEquivPow d n)).trans
      (splitTupleEquiv (Fin d) m n)).trans
      (tupleEquivPow d (m + n)).symm)

lemma permCPTP_tensorPowAddEquiv_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    (permCPTP (tensorPowAddEquiv d m n)).apply (matTensorPow A m ⊗ₘ matTensorPow A n) =
      matTensorPow A (m + n) := by
  ext p q
  rw [permCPTP_apply_entry]
  let x : Fin (m + n) → Fin d := tupleEquivPow d (m + n) p
  let y : Fin (m + n) → Fin d := tupleEquivPow d (m + n) q
  have hp : p = (tupleEquivPow d (m + n)).symm x := ((tupleEquivPow d (m + n)).symm_apply_apply p).symm
  have hq : q = (tupleEquivPow d (m + n)).symm y := ((tupleEquivPow d (m + n)).symm_apply_apply q).symm
  let sx := (splitTupleEquiv (Fin d) m n).symm x
  let sy := (splitTupleEquiv (Fin d) m n).symm y
  have hsymm_p : (tensorPowAddEquiv d m n).symm p =
      finProdFinEquiv ((tupleEquivPow d m).symm sx.1, (tupleEquivPow d n).symm sx.2) := by
    simp [tensorPowAddEquiv, Prod.map, sx, x]
  have hsymm_q : (tensorPowAddEquiv d m n).symm q =
      finProdFinEquiv ((tupleEquivPow d m).symm sy.1, (tupleEquivPow d n).symm sy.2) := by
    simp [tensorPowAddEquiv, Prod.map, sy, y]
  rw [hsymm_p, hsymm_q, matTensor_apply]
  simp only [Equiv.symm_apply_apply]
  rw [hp, hq, matTensorPow_apply_tuple, matTensorPow_apply_tuple, matTensorPow_apply_tuple]
  rw [Fin.prod_univ_add]
  rfl

lemma loewner_matTensor {d₁ d₂ : ℕ}
    {P₁ A₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {P₂ A₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hP₁ : IsPSD P₁) (hA₂ : IsPSD A₂) (hle₁ : P₁ ≼ₗ A₁) (hle₂ : P₂ ≼ₗ A₂) :
    (P₁ ⊗ₘ P₂) ≼ₗ (A₁ ⊗ₘ A₂) := by
  unfold LoewnerLE at hle₁ hle₂ ⊢
  have hdecomp : (A₁ ⊗ₘ A₂) - (P₁ ⊗ₘ P₂) =
      ((A₁ - P₁) ⊗ₘ A₂) + (P₁ ⊗ₘ (A₂ - P₂)) := by
    ext q r
    simp only [Matrix.sub_apply, Matrix.add_apply, matTensor_apply]
    ring
  rw [hdecomp]
  exact (hle₁.matTensor hA₂).add (hP₁.matTensor hle₂)

lemma matTensor_smul_smul {d₁ d₂ : ℕ} (c₁ c₂ : ℂ)
    (A₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (A₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (c₁ • A₁) ⊗ₘ (c₂ • A₂) = (c₁ * c₂) • (A₁ ⊗ₘ A₂) := by
  ext q r
  simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Joint Subadditivity of `(n : ℝ) * U_{X, n}(x, y)`**:
    `(m + n) U_{X, m + n}((m x₁ + n x₂)/(m + n), (m y₁ + n y₂)/(m + n)) ≤ m U_{X, m}(x₁, y₁) + n U_{X, n}(x₂, y₂)`. -/
theorem finiteJointExponentPotential_joint_subadd {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x₁ y₁ x₂ y₂ : ℝ) :
    ((m + n : ℕ) : ℝ) * finiteJointExponentPotential X (m + n)
        (((m : ℝ) * x₁ + (n : ℝ) * x₂) / ((m + n : ℕ) : ℝ))
        (((m : ℝ) * y₁ + (n : ℝ) * y₂) / ((m + n : ℕ) : ℝ)) ≤
      (m : ℝ) * finiteJointExponentPotential X m x₁ y₁ +
      (n : ℝ) * finiteJointExponentPotential X n x₂ y₂ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by push_cast; linarith only [hm_pos, hn_pos]
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := ne_of_gt hmn_pos
  let Am := matTensorPow (X 0) m
  let Bm := matTensorPow (X 1) m
  let An := matTensorPow (X 0) n
  let Bn := matTensorPow (X 1) n
  have hAm := isDensityMatrix_matTensorPow (hX 0) m
  have hBm := isDensityMatrix_matTensorPow (hX 1) m
  have hAn := isDensityMatrix_matTensorPow (hX 0) n
  have hBn := isDensityMatrix_matTensorPow (hX 1) n
  let x_avg := ((m : ℝ) * x₁ + (n : ℝ) * x₂) / ((m + n : ℕ) : ℝ)
  let y_avg := ((m : ℝ) * y₁ + (n : ℝ) * y₂) / ((m + n : ℕ) : ℝ)
  have hfid_prod :
      blockMaxRootFidelity m Am Bm x₁ y₁ * blockMaxRootFidelity n An Bn x₂ y₂ ≤
        blockMaxRootFidelity (m + n) (matTensorPow (X 0) (m + n)) (matTensorPow (X 1) (m + n))
          x_avg y_avg := by
    let e := tensorPowAddEquiv d m n
    have heq_mn : blockMaxRootFidelity (m + n) (matTensorPow (X 0) (m + n))
        (matTensorPow (X 1) (m + n)) x_avg y_avg =
        blockMaxRootFidelity (m + n) (Am ⊗ₘ An) (Bm ⊗ₘ Bn) x_avg y_avg := by
      rw [← permCPTP_tensorPowAddEquiv_apply (X 0) m n,
          ← permCPTP_tensorPowAddEquiv_apply (X 1) m n]
      exact blockMaxRootFidelity_eq_of_round_trip (permCPTP e) (permCPTP e.symm) (m + n)
        (hAm.1.matTensor hAn.1) (hBm.1.matTensor hBn.1)
        (permCPTP_round_trip e _) (permCPTP_round_trip e _) x_avg y_avg
    rw [heq_mn]
    -- Fix feasible `(P₁, Q₁)` and vary `(P₂, Q₂)`, then vary `(P₁, Q₁)`
    have hpos₂ := blockMaxRootFidelity_pos n hAn hBn
      (trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n) x₂ y₂
    have hstep1 : ∀ P₁ Q₁, JointExponentFeasible m Am Bm x₁ y₁ P₁ Q₁ →
        rootFidelity P₁ Q₁ * blockMaxRootFidelity n An Bn x₂ y₂ ≤
          blockMaxRootFidelity (m + n) (Am ⊗ₘ An) (Bm ⊗ₘ Bn) x_avg y_avg := by
      intro P₁ Q₁ hfeas₁
      by_cases h0 : rootFidelity P₁ Q₁ = 0
      · rw [h0, zero_mul]
        have h00 := le_blockMaxRootFidelity
          (jointExponentFeasible_zero (m + n) (hAm.1.matTensor hAn.1) (hBm.1.matTensor hBn.1) x_avg y_avg)
        exact le_trans (rootFidelity_nonneg _ _) h00
      · have hrf₁_pos : 0 < rootFidelity P₁ Q₁ :=
          lt_of_le_of_ne (rootFidelity_nonneg _ _) (Ne.symm h0)
        rw [← le_div_iff₀' hrf₁_pos]
        refine blockMaxRootFidelity_le_of_forall hAn.1 hBn.1 fun P₂ Q₂ hfeas₂ => ?_
        rw [le_div_iff₀' hrf₁_pos, ← rootFidelity_matTensor hfeas₁.1 hfeas₁.2.1 hfeas₂.1 hfeas₂.2.1]
        refine le_blockMaxRootFidelity ⟨hfeas₁.1.matTensor hfeas₂.1, hfeas₁.2.1.matTensor hfeas₂.2.1,
          ?_, ?_, ?_, ?_⟩
        · have h1 := loewner_matTensor hfeas₁.1
            (hAn.1.smul_real (le_of_lt (Real.exp_pos _))) hfeas₁.2.2.1 hfeas₂.2.2.1
          rw [matTensor_smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h1
          have hexp_x : Real.exp ((m : ℝ) * x₁ + (n : ℝ) * x₂) =
              Real.exp (((m + n : ℕ) : ℝ) * x_avg) := by
            congr 1; dsimp [x_avg]; field_simp [hmn_ne]
          rwa [hexp_x] at h1
        · have h2 := loewner_matTensor hfeas₁.2.1
            (hBn.1.smul_real (le_of_lt (Real.exp_pos _))) hfeas₁.2.2.2.1 hfeas₂.2.2.2.1
          rw [matTensor_smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at h2
          have hexp_y : Real.exp ((m : ℝ) * y₁ + (n : ℝ) * y₂) =
              Real.exp (((m + n : ℕ) : ℝ) * y_avg) := by
            congr 1; dsimp [y_avg]; field_simp [hmn_ne]
          rwa [hexp_y] at h2
        · have htr1 : Matrix.trace P₁ = ((Matrix.trace P₁).re : ℂ) :=
            Complex.ext rfl (by rw [Complex.ofReal_im]; exact isHermitian_trace_im_zero hfeas₁.1.1)
          have htr2 : Matrix.trace P₂ = ((Matrix.trace P₂).re : ℂ) :=
            Complex.ext rfl (by rw [Complex.ofReal_im]; exact isHermitian_trace_im_zero hfeas₂.1.1)
          rw [matTensor_trace, htr1, htr2, ← Complex.ofReal_mul, Complex.ofReal_re]
          nlinarith only [hfeas₁.1.trace_re_nonneg, hfeas₂.1.trace_re_nonneg,
            hfeas₁.2.2.2.2.1, hfeas₂.2.2.2.2.1]
        · have htr1 : Matrix.trace Q₁ = ((Matrix.trace Q₁).re : ℂ) :=
            Complex.ext rfl (by rw [Complex.ofReal_im]; exact isHermitian_trace_im_zero hfeas₁.2.1.1)
          have htr2 : Matrix.trace Q₂ = ((Matrix.trace Q₂).re : ℂ) :=
            Complex.ext rfl (by rw [Complex.ofReal_im]; exact isHermitian_trace_im_zero hfeas₂.2.1.1)
          rw [matTensor_trace, htr1, htr2, ← Complex.ofReal_mul, Complex.ofReal_re]
          nlinarith only [hfeas₁.2.1.trace_re_nonneg, hfeas₂.2.1.trace_re_nonneg,
            hfeas₁.2.2.2.2.2, hfeas₂.2.2.2.2.2]
    rw [← le_div_iff₀ hpos₂]
    refine blockMaxRootFidelity_le_of_forall hAm.1 hBm.1 fun P₁ Q₁ hfeas₁ => ?_
    rw [le_div_iff₀ hpos₂]
    exact hstep1 P₁ Q₁ hfeas₁
  have hpos_m := blockMaxRootFidelity_pos m hAm hBm
    (trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) m) x₁ y₁
  have hpos_n := blockMaxRootFidelity_pos n hAn hBn
    (trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n) x₂ y₂
  have hlog := Real.log_le_log (mul_pos hpos_m hpos_n) hfid_prod
  rw [Real.log_mul (ne_of_gt hpos_m) (ne_of_gt hpos_n)] at hlog
  unfold finiteJointExponentPotential blockJointExponentPotential
  have halg_m : (m : ℝ) * (-(2 / (m : ℝ)) * Real.log (blockMaxRootFidelity m Am Bm x₁ y₁)) =
      -2 * Real.log (blockMaxRootFidelity m Am Bm x₁ y₁) := by field_simp [hm_ne]
  have halg_n : (n : ℝ) * (-(2 / (n : ℝ)) * Real.log (blockMaxRootFidelity n An Bn x₂ y₂)) =
      -2 * Real.log (blockMaxRootFidelity n An Bn x₂ y₂) := by field_simp [hn_ne]
  have halg_mn : ((m + n : ℕ) : ℝ) *
      (-(2 / ((m + n : ℕ) : ℝ)) *
        Real.log (blockMaxRootFidelity (m + n) (matTensorPow (X 0) (m + n))
          (matTensorPow (X 1) (m + n)) x_avg y_avg)) =
      -2 * Real.log (blockMaxRootFidelity (m + n) (matTensorPow (X 0) (m + n))
        (matTensorPow (X 1) (m + n)) x_avg y_avg) := by field_simp [hmn_ne]
  dsimp [Am, Bm, An, Bn, x_avg, y_avg] at halg_m halg_n halg_mn hlog
  linarith only [hlog, halg_m, halg_n, halg_mn]

/-- Pointwise Fekete convergence `lim_{n → ∞} U_{X, n}(x, y) = U_X(x, y)` and lower bound
    `0 ≤ U_X(x, y) ≤ U_{X, n}(x, y)`. -/
lemma jointExponentPotential_le_finite {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    0 ≤ jointExponentPotential X x y ∧
    jointExponentPotential X x y ≤ finiteJointExponentPotential X n x y := by
  have hb : BddBelow { val : ℝ | ∃ k : ℕ, 1 ≤ k ∧ val = finiteJointExponentPotential X k x y } := by
    refine ⟨0, ?_⟩
    rintro val ⟨k, hk, rfl⟩
    exact finiteJointExponentPotential_nonneg hX hX_no hk x y
  refine ⟨?_, csInf_le hb ⟨n, hn, rfl⟩⟩
  refine le_csInf ⟨finiteJointExponentPotential X 1 x y, 1, le_refl 1, rfl⟩ ?_
  rintro val ⟨k, hk, rfl⟩
  exact finiteJointExponentPotential_nonneg hX hX_no hk x y

theorem tendsto_pointwise_finiteJointExponentPotential {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      |finiteJointExponentPotential X n x y - jointExponentPotential X x y| < ε := by
  let a : ℕ → ℝ := fun k => (k : ℝ) * finiteJointExponentPotential X k x y
  have ha_sub : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n := by
    intro m n hm hn
    have h := finiteJointExponentPotential_joint_subadd hX hX_no hm hn x y x y
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hmn_ne : ((m + n : ℕ) : ℝ) ≠ 0 := by
      have hp : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by push_cast; linarith only [hm_pos, hn_pos]
      exact ne_of_gt hp
    have hx_id : ((m : ℝ) * x + (n : ℝ) * x) / ((m + n : ℕ) : ℝ) = x := by
      have h1 : (m : ℝ) * x + (n : ℝ) * x = ((m + n : ℕ) : ℝ) * x := by push_cast; ring
      rw [h1, mul_div_cancel_left₀ x hmn_ne]
    have hy_id : ((m : ℝ) * y + (n : ℝ) * y) / ((m + n : ℕ) : ℝ) = y := by
      have h1 : (m : ℝ) * y + (n : ℝ) * y = ((m + n : ℕ) : ℝ) * y := by push_cast; ring
      rw [h1, mul_div_cancel_left₀ y hmn_ne]
    rwa [hx_id, hy_id] at h
  have ha_mul : ∀ {m : ℕ}, 1 ≤ m → ∀ q : ℕ, 1 ≤ q → a (q * m) ≤ (q : ℝ) * a m := by
    intro m hm q
    induction q with
    | zero => intro h0; omega
    | succ q ih =>
      intro _
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
        have hqm1 : 1 ≤ q * m := by
          calc
            1 = 1 * 1 := rfl
            _ ≤ q * m := Nat.mul_le_mul hq1 hm
        have hadd : (q + 1) * m = q * m + m := Nat.succ_mul q m
        rw [hadd]
        calc
          a (q * m + m) ≤ a (q * m) + a m := ha_sub hqm1 hm
          _ ≤ (q : ℝ) * a m + a m := add_le_add (ih hq1) (le_refl _)
          _ = ((q + 1 : ℕ) : ℝ) * a m := by push_cast; ring
  -- Choose `m ≥ 1` such that `U_{X, m}(x, y) < U_X(x, y) + ε / 2`
  have hlt_inf : ∃ m : ℕ, 1 ≤ m ∧
      finiteJointExponentPotential X m x y < jointExponentPotential X x y + ε / 2 := by
    by_contra hall
    have hge : jointExponentPotential X x y + ε / 2 ≤ jointExponentPotential X x y := by
      refine le_csInf ⟨finiteJointExponentPotential X 1 x y, 1, le_refl 1, rfl⟩ ?_
      rintro val ⟨m, hm, rfl⟩
      by_contra hlt
      exact hall ⟨m, hm, not_le.mp hlt⟩
    linarith only [hε, hge]
  rcases hlt_inf with ⟨m, hm, hm_lt⟩
  -- Bound the remainder `r ∈ {1, ..., 2 m - 1}` by `(2 m - 1) * a 1`!
  have ha_rem : ∀ k : ℕ, 1 ≤ k → a k ≤ (k : ℝ) * a 1 := by
    intro k hk
    simpa using ha_mul (le_refl 1) k hk
  let C_rem : ℝ := (2 * (m : ℝ)) * a 1
  have hC_nn : 0 ≤ C_rem := by
    dsimp [C_rem, a]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg 1) (finiteJointExponentPotential_nonneg hX hX_no (le_refl 1) x y))
  let N₀ : ℕ := max (2 * m) (Nat.ceil (2 * C_rem / ε) + 1)
  have hN₀_ge1 : 1 ≤ N₀ := le_trans (by omega : 1 ≤ 2 * m) (le_max_left _ _)
  refine ⟨N₀, hN₀_ge1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀_ge1 hn
  have hn_ge_2m : 2 * m ≤ n := le_trans (le_max_left _ _) hn
  have hm_pos_nat : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  -- Write `n = q' * m + r'` with `q' ≥ 1` and `m ≤ r' < 2 * m`!
  let q0 : ℕ := n / m
  let r0 : ℕ := n % m
  have hdiv : q0 * m + r0 = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
  have hq0_ge2 : 2 ≤ q0 := (Nat.le_div_iff_mul_le hm_pos_nat).mpr hn_ge_2m
  let q' : ℕ := q0 - 1
  let r' : ℕ := m + r0
  have hq'_ge1 : 1 ≤ q' := by dsimp [q']; omega
  have hr'_ge1 : 1 ≤ r' := by dsimp [r']; omega
  have hr'_le : r' ≤ 2 * m := by
    have hmod_lt : r0 < m := Nat.mod_lt n hm_pos_nat
    dsimp [r']; omega
  have hdecomp_n : q' * m + r' = n := by
    have h1 : (q' + 1) * m + r0 = n := by
      have hqq : q' + 1 = q0 := by dsimp [q']; omega
      rw [hqq, hdiv]
    dsimp [r']
    calc
      q' * m + (m + r0) = (q' + 1) * m + r0 := by ring
      _ = n := h1
  have hqm1 : 1 ≤ q' * m := by
    calc
      1 = 1 * 1 := rfl
      _ ≤ q' * m := Nat.mul_le_mul hq'_ge1 hm
  have han_le : a n ≤ (n : ℝ) * finiteJointExponentPotential X m x y + C_rem := by
    conv_lhs => rw [← hdecomp_n]
    calc
      a (q' * m + r') ≤ a (q' * m) + a r' := ha_sub hqm1 hr'_ge1
      _ ≤ (q' : ℝ) * a m + (r' : ℝ) * a 1 := add_le_add (ha_mul hm q' hq'_ge1) (ha_rem r' hr'_ge1)
      _ ≤ ((q' : ℝ) * (m : ℝ)) * finiteJointExponentPotential X m x y + C_rem := by
            have ham : (q' : ℝ) * a m = ((q' : ℝ) * (m : ℝ)) * finiteJointExponentPotential X m x y := by
              dsimp [a]; ring
            have hrem_le : (r' : ℝ) * a 1 ≤ C_rem := by
              dsimp [C_rem]
              have hr_cast : (r' : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr'_le
              have ha1_nn : 0 ≤ a 1 := by
                dsimp [a]; exact mul_nonneg (Nat.cast_nonneg 1)
                  (finiteJointExponentPotential_nonneg hX hX_no (le_refl 1) x y)
              exact mul_le_mul_of_nonneg_right hr_cast ha1_nn
            linarith only [ham, hrem_le]
      _ ≤ (n : ℝ) * finiteJointExponentPotential X m x y + C_rem := by
            have hqm_le_n : (q' : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
              have hnat : q' * m ≤ n := by omega
              exact_mod_cast hnat
            have hUm_nn := finiteJointExponentPotential_nonneg hX hX_no hm x y
            have hmul := mul_le_mul_of_nonneg_right hqm_le_n hUm_nn
            linarith only [hmul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hUn_le : finiteJointExponentPotential X n x y ≤
      finiteJointExponentPotential X m x y + C_rem / (n : ℝ) := by
    change (n : ℝ) * finiteJointExponentPotential X n x y ≤
      (n : ℝ) * finiteJointExponentPotential X m x y + C_rem at han_le
    have hdiv_le := (le_div_iff₀' hn_pos).mpr han_le
    have hrhs : ((n : ℝ) * finiteJointExponentPotential X m x y + C_rem) / (n : ℝ) =
        finiteJointExponentPotential X m x y + C_rem / (n : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
    linarith only [hdiv_le, hrhs]
  have hCn_lt : C_rem / (n : ℝ) < ε / 2 := by
    have hn_gt : 2 * C_rem / ε < (n : ℝ) := by
      have hceil_lt : (Nat.ceil (2 * C_rem / ε) : ℝ) < (n : ℝ) := by
        have hnat : Nat.ceil (2 * C_rem / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
        exact_mod_cast hnat
      exact lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hε).mp hn_gt
    nlinarith only [h1]
  have hlow := (jointExponentPotential_le_finite hX hX_no hn1 x y).2
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith only [hUn_le, hm_lt, hCn_lt]

/-- Single-copy positive-eigenvalue exponent saturation horizon `H_A = max_{α_i > 0} (-log α_i) ≥ 0`. -/
def stateExponentHorizon {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if h : 0 < d ∧ A.IsHermitian then
    Finset.univ.sup' ⟨⟨0, h.1⟩, Finset.mem_univ _⟩
      (fun i => if 0 < h.2.eigenvalues i then max (-Real.log (h.2.eigenvalues i)) 0 else 0)
  else 0

lemma stateExponentHorizon_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ stateExponentHorizon A := by
  unfold stateExponentHorizon
  by_cases h : 0 < d ∧ A.IsHermitian
  · simp only [h]
    have h0 : 0 ≤ (if 0 < h.2.eigenvalues ⟨0, h.1⟩ then
        max (-Real.log (h.2.eigenvalues ⟨0, h.1⟩)) 0 else 0) := by
      split_ifs
      · exact le_max_right _ _
      · exact le_refl 0
    exact le_trans h0
      (Finset.le_sup'
        (fun i => if 0 < h.2.eigenvalues i then max (-Real.log (h.2.eigenvalues i)) 0 else 0)
        (Finset.mem_univ ⟨0, h.1⟩))
  · simp [h]

lemma supportProj_loewner_exp_horizon {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) :
    supportProj A ≼ₗ ((Real.exp (stateExponentHorizon A) : ℝ) : ℂ) • A := by
  let hAH := hA.1
  let U : Matrix (Fin d) (Fin d) ℂ := hAH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hAH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hAH.eigenvectorUnitary
  have hspec := isHermitian_spectral_eq hAH
  have hsupp : supportProj A =
      U * Matrix.diagonal (fun i => ((if 0 < hAH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ := by
    unfold supportProj
    rw [matPosRpow_eq_of_unitary_diag hAH hU hUU hAH.eigenvalues hspec 0]
    have hfn : (fun i : Fin d => ((if 0 < hAH.eigenvalues i then (hAH.eigenvalues i) ^ (0 : ℝ) else 0 : ℝ) : ℂ)) =
        (fun i : Fin d => ((if 0 < hAH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
      funext i
      by_cases hpos : 0 < hAH.eigenvalues i <;> simp [hpos]
    rw [hfn]
  unfold LoewnerLE
  let cA : ℝ := Real.exp (stateExponentHorizon A)
  change IsPSD ((cA : ℂ) • A - supportProj A)
  have hdiff : (cA : ℂ) • A - supportProj A =
      U * Matrix.diagonal (fun i =>
        ((cA * hAH.eigenvalues i -
          (if 0 < hAH.eigenvalues i then 1 else 0) : ℝ) : ℂ)) * Uᴴ := by
    rw [hsupp]
    conv_lhs => arg 1; rw [hspec]
    change (cA : ℂ) • (U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ) -
        (U * Matrix.diagonal (fun i => ((if 0 < hAH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ) = _
    rw [conj_unitary_diag_smul, conj_unitary_diag_sub]
    congr 2; ext i; push_cast; rfl
  rw [hdiff]
  refine (isPSD_diagonal_of_nonneg _ fun i => ?_).conj U
  dsimp [cA]
  by_cases hpos : 0 < hAH.eigenvalues i
  · simp only [hpos, ↓reduceIte, sub_nonneg]
    have hcond : 0 < d ∧ A.IsHermitian := ⟨hd, hAH⟩
    have hle_H : -Real.log (hAH.eigenvalues i) ≤ stateExponentHorizon A := by
      unfold stateExponentHorizon
      simp only [hcond]
      have h1 : -Real.log (hcond.2.eigenvalues i) ≤
          (if 0 < hcond.2.eigenvalues i then max (-Real.log (hcond.2.eigenvalues i)) 0 else 0) := by
        simp only [hpos, ↓reduceIte]
        exact le_max_left _ _
      exact le_trans h1
        (Finset.le_sup'
          (fun k => if 0 < hcond.2.eigenvalues k then max (-Real.log (hcond.2.eigenvalues k)) 0 else 0)
          (Finset.mem_univ i))
    have hexp := Real.exp_le_exp.mpr hle_H
    rw [Real.exp_neg, Real.exp_log hpos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hpos)
    rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
  · simp only [hpos, ↓reduceIte, sub_zero]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (hA.eigenvalues_nonneg i)

lemma supportProj_matTensorPow_loewner_horizon {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsPSD A) (n : ℕ) :
    supportProj (matTensorPow A n) ≼ₗ
      ((Real.exp ((n : ℝ) * stateExponentHorizon A) : ℝ) : ℂ) • matTensorPow A n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
    change supportProj (1 : Matrix (Fin 1) (Fin 1) ℂ) ≼ₗ (1 : Matrix (Fin 1) (Fin 1) ℂ)
    have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) *
          Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
      ext i j; fin_cases i; fin_cases j; simp
    have hsupp1 : supportProj (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      rw [supportProj, matPosRpow_eq_of_unitary_diag isHermitian_one (by simp) (by simp)
        (fun _ => 1) h1_diag 0]
      ext i j; fin_cases i; fin_cases j; simp
    rw [hsupp1]
    exact LoewnerLE.refl _
  | succ n ih =>
    change supportProj (matTensorPow A n ⊗ₘ A) ≼ₗ
      ((Real.exp (((n + 1 : ℕ) : ℝ) * stateExponentHorizon A) : ℝ) : ℂ) • (matTensorPow A n ⊗ₘ A)
    unfold supportProj at ih ⊢
    rw [matPosRpow_matTensor (isPSD_matTensorPow hA n) hA 0]
    have h1 := supportProj_loewner_exp_horizon hd hA
    unfold supportProj at h1
    have hprod := loewner_matTensor
      (isPSD_matPosRpow (isPSD_matTensorPow hA n).1 0)
      (hA.smul_real (le_of_lt (Real.exp_pos _))) ih h1
    rw [matTensor_smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at hprod
    have hexp : (n : ℝ) * stateExponentHorizon A + stateExponentHorizon A =
        ((n + 1 : ℕ) : ℝ) * stateExponentHorizon A := by push_cast; ring
    rwa [hexp] at hprod

lemma psd_loewner_one_of_trace_le_one {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hP : IsPSD P) (htr : (Matrix.trace P).re ≤ 1) :
    P ≼ₗ 1 := by
  let hPH := hP.1
  let U : Matrix (Fin D) (Fin D) ℂ := hPH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hPH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hPH.eigenvectorUnitary
  have hspec := isHermitian_spectral_eq hPH
  have hsum_ev : ∑ i : Fin D, hPH.eigenvalues i = (Matrix.trace P).re := by
    conv_rhs => rw [hspec]
    rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag]
  have hev_le1 : ∀ i : Fin D, hPH.eigenvalues i ≤ 1 := fun i => by
    have hle : hPH.eigenvalues i ≤ ∑ k : Fin D, hPH.eigenvalues k :=
      Finset.single_le_sum (fun k _ => hP.eigenvalues_nonneg k) (Finset.mem_univ i)
    linarith only [hle, hsum_ev, htr]
  unfold LoewnerLE
  have h1_eq : (1 : Matrix (Fin D) (Fin D) ℂ) =
      U * Matrix.diagonal (fun _ : Fin D => ((1 : ℝ) : ℂ)) * Uᴴ := by
    simp [diagonal_one, hUU]
  have hdiff : (1 : Matrix (Fin D) (Fin D) ℂ) - P =
      U * Matrix.diagonal (fun i => ((1 - hPH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [h1_eq, hspec]
    rw [conj_unitary_diag_sub]
    congr 2; ext i; push_cast; rfl
  rw [hdiff]
  exact (isPSD_diagonal_of_nonneg _ fun i => sub_nonneg.mpr (hev_le1 i)).conj U

lemma psd_loewner_supportProj_of_loewner_smul_and_trace_le_one {D : ℕ}
    {P A : Matrix (Fin D) (Fin D) ℂ} {c : ℝ}
    (hP : IsPSD P) (hA : IsPSD A) (hPA : P ≼ₗ (c : ℂ) • A) (htr : (Matrix.trace P).re ≤ 1) :
    P ≼ₗ supportProj A := by
  let PA := supportProj A
  have hPA_proj : IsOrthProj PA := isOrthProj_supportProj hA.1
  have h1PA_H : (1 - PA).IsHermitian := isHermitian_one.sub hPA_proj.1
  have h1PA_A : (1 - PA) * A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self_psd hA, sub_self]
  have h1PA_cA : (1 - PA) * ((c : ℂ) • A) * (1 - PA)ᴴ = 0 := by
    rw [Matrix.mul_smul, h1PA_A, smul_zero, Matrix.zero_mul]
  -- Since `0 ≼ₗ P ≼ₗ c • A`, `(1 - PA) * P * (1 - PA)ᴴ = 0`, hence `(1 - PA) * √P = 0` and `(1 - PA) * P = 0`!
  have hsqP_H : (psdSqrt P)ᴴ = psdSqrt P := (isPSD_matPosRpow hP.1 (1 / 2)).1.eq
  have h1PA_P_conj : (1 - PA) * P * (1 - PA)ᴴ = 0 := by
    let Z := (1 - PA) * psdSqrt P
    have hZZ : (1 - PA) * P * (1 - PA)ᴴ = Z * Zᴴ := by
      dsimp [Z]
      rw [conjTranspose_mul, hsqP_H]
      calc
        (1 - PA) * P * (1 - PA)ᴴ = (1 - PA) * (psdSqrt P * psdSqrt P) * (1 - PA)ᴴ := by
          rw [psdSqrt_mul_self hP]
        _ = (1 - PA) * psdSqrt P * (psdSqrt P * (1 - PA)ᴴ) := by simp [Matrix.mul_assoc]
    have hle0 : (Matrix.trace (Z * Zᴴ)).re ≤ 0 := by
      have hdiff_psd : IsPSD ((1 - PA) * ((c : ℂ) • A - P) * (1 - PA)ᴴ) := hPA.conj (1 - PA)
      have hdiff_eq : (1 - PA) * ((c : ℂ) • A - P) * (1 - PA)ᴴ = -(Z * Zᴴ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, h1PA_cA, hZZ, zero_sub]
      rw [hdiff_eq] at hdiff_psd
      have htr_nn := hdiff_psd.trace_re_nonneg
      rw [trace_neg, Complex.neg_re] at htr_nn
      linarith only [htr_nn]
    have htr0 : (Matrix.trace (Z * Zᴴ)).re = 0 :=
      le_antisymm hle0 (isPSD_mul_conjTranspose Z).trace_re_nonneg
    have hZ0 : Z = 0 := matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr0
    rw [hZZ, hZ0, Matrix.zero_mul]
  have h1PA_sqrtP : (1 - PA) * psdSqrt P = 0 := by
    let Z := (1 - PA) * psdSqrt P
    have hZZ : Z * Zᴴ = 0 := by
      dsimp [Z]
      rw [conjTranspose_mul, hsqP_H]
      calc
        (1 - PA) * psdSqrt P * (psdSqrt P * (1 - PA)ᴴ)
            = (1 - PA) * (psdSqrt P * psdSqrt P) * (1 - PA)ᴴ := by simp [Matrix.mul_assoc]
        _ = (1 - PA) * P * (1 - PA)ᴴ := by rw [psdSqrt_mul_self hP]
        _ = 0 := h1PA_P_conj
    have htr0 : (Matrix.trace (Z * Zᴴ)).re = 0 := by rw [hZZ, trace_zero, Complex.zero_re]
    exact matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr0
  have hPA_P : PA * P = P := by
    have h0 : (1 - PA) * P = 0 := by
      calc
        (1 - PA) * P = ((1 - PA) * psdSqrt P) * psdSqrt P := by
          rw [Matrix.mul_assoc, psdSqrt_mul_self hP]
        _ = 0 := by rw [h1PA_sqrtP, Matrix.zero_mul]
    rw [Matrix.sub_mul, Matrix.one_mul] at h0
    exact (sub_eq_zero.mp h0).symm
  have hP_PA : P * PA = P := by
    have h := congrArg Matrix.conjTranspose hPA_P
    rw [conjTranspose_mul, hP.1.eq, hPA_proj.1.eq] at h
    exact h
  have hP_le1 := psd_loewner_one_of_trace_le_one hP htr
  unfold LoewnerLE at hP_le1 ⊢
  have hconj := hP_le1.conj PA
  have hsimp : PA * (1 - P) * PAᴴ = PA - P := by
    rw [hPA_proj.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPA_proj.2,
      hPA_P, hP_PA]
  rwa [hsimp] at hconj

/-- **Exact Finite-Sample Exponent Saturation Theorem**:
    for all `n ≥ 1` and all `x, y : ℝ`,
    `U_{X, n}(x, y) = U_{X, n}(min(x, H_{X_0}), min(y, H_{X_1}))`. -/
theorem finiteJointExponentPotential_eq_min_horizon {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (n : ℕ) (x y : ℝ) :
    finiteJointExponentPotential X n x y =
      finiteJointExponentPotential X n
        (min x (stateExponentHorizon (X 0))) (min y (stateExponentHorizon (X 1))) := by
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    subst hd0
    have hM0 : X 0 = 0 := Matrix.ext fun i => Fin.elim0 i
    have htr := (hX 0).2
    rw [hM0, trace_zero] at htr
    exact zero_ne_one htr
  unfold finiteJointExponentPotential blockJointExponentPotential blockMaxRootFidelity
  congr 2
  have hset_eq :
      { f : ℝ | ∃ P Q, JointExponentFeasible n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y P Q ∧
          f = rootFidelity P Q } =
      { f : ℝ | ∃ P Q, JointExponentFeasible n (matTensorPow (X 0) n) (matTensorPow (X 1) n)
          (min x (stateExponentHorizon (X 0))) (min y (stateExponentHorizon (X 1))) P Q ∧
          f = rootFidelity P Q } := by
    ext f
    constructor
    · rintro ⟨P, Q, hfeas, rfl⟩
      refine ⟨P, Q, ⟨hfeas.1, hfeas.2.1, ?_, ?_, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩, rfl⟩
      · rcases min_cases x (stateExponentHorizon (X 0)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]; exact hfeas.2.2.1
        · rw [hmin]
          exact (psd_loewner_supportProj_of_loewner_smul_and_trace_le_one
            hfeas.1 (isPSD_matTensorPow (hX 0).1 n) hfeas.2.2.1 hfeas.2.2.2.2.1).trans
            (supportProj_matTensorPow_loewner_horizon hd (hX 0).1 n)
      · rcases min_cases y (stateExponentHorizon (X 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]; exact hfeas.2.2.2.1
        · rw [hmin]
          exact (psd_loewner_supportProj_of_loewner_smul_and_trace_le_one
            hfeas.2.1 (isPSD_matTensorPow (hX 1).1 n) hfeas.2.2.2.1 hfeas.2.2.2.2.2).trans
            (supportProj_matTensorPow_loewner_horizon hd (hX 1).1 n)
    · rintro ⟨P, Q, hfeas, rfl⟩
      refine ⟨P, Q, ⟨hfeas.1, hfeas.2.1, ?_, ?_, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩, rfl⟩
      · refine hfeas.2.2.1.trans ?_
        unfold LoewnerLE
        rw [← sub_smul, ← Complex.ofReal_sub]
        exact (isPSD_matTensorPow (hX 0).1 n).smul_real (sub_nonneg.mpr (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n))))
      · refine hfeas.2.2.2.1.trans ?_
        unfold LoewnerLE
        rw [← sub_smul, ← Complex.ofReal_sub]
        exact (isPSD_matTensorPow (hX 1).1 n).smul_real (sub_nonneg.mpr (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n))))
  rw [hset_eq]

lemma jointExponentPotential_eq_min_horizon {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (x y : ℝ) :
    jointExponentPotential X x y =
      jointExponentPotential X
        (min x (stateExponentHorizon (X 0))) (min y (stateExponentHorizon (X 1))) := by
  unfold jointExponentPotential
  congr 1
  ext val
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, finiteJointExponentPotential_eq_min_horizon hX n x y⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, (finiteJointExponentPotential_eq_min_horizon hX n x y).symm⟩

/-- Coordinatewise monotonicity (antitonicity) of the asymptotic potential `U_X`. -/
theorem jointExponentPotential_antitone {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    jointExponentPotential X x₂ y₂ ≤ jointExponentPotential X x₁ y₁ := by
  refine le_csInf ⟨finiteJointExponentPotential X 1 x₁ y₁, 1, le_refl 1, rfl⟩ ?_
  rintro val ⟨n, hn, rfl⟩
  exact le_trans (jointExponentPotential_le_finite hX hX_no hn x₂ y₂).2
    (finiteJointExponentPotential_antitone hX hX_no hn hx hy)

/-- Joint and separate `1`-Lipschitz property of `U_X`. -/
theorem jointExponentPotential_lipschitz {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (x₁ y₁ x₂ y₂ : ℝ) :
    |jointExponentPotential X x₁ y₁ - jointExponentPotential X x₂ y₂| ≤
      |x₁ - x₂| + |y₁ - y₂| := by
  rw [abs_le]
  constructor
  · have hbound : jointExponentPotential X x₂ y₂ - (|x₁ - x₂| + |y₁ - y₂|) ≤
        jointExponentPotential X x₁ y₁ := by
      refine le_csInf ⟨finiteJointExponentPotential X 1 x₁ y₁, 1, le_refl 1, rfl⟩ ?_
      rintro val ⟨n, hn, rfl⟩
      have hlip := (abs_le.mp (finiteJointExponentPotential_lipschitz hX hX_no hn x₁ y₁ x₂ y₂)).1
      have hle := (jointExponentPotential_le_finite hX hX_no hn x₂ y₂).2
      linarith only [hlip, hle]
    linarith only [hbound]
  · have hbound : jointExponentPotential X x₁ y₁ - (|x₁ - x₂| + |y₁ - y₂|) ≤
        jointExponentPotential X x₂ y₂ := by
      refine le_csInf ⟨finiteJointExponentPotential X 1 x₂ y₂, 1, le_refl 1, rfl⟩ ?_
      rintro val ⟨n, hn, rfl⟩
      have hlip := (abs_le.mp (finiteJointExponentPotential_lipschitz hX hX_no hn x₁ y₁ x₂ y₂)).2
      have hle := (jointExponentPotential_le_finite hX hX_no hn x₁ y₁).2
      linarith only [hlip, hle]
    linarith only [hbound]

lemma jointExponentPotential_lipschitz_fst {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (x₁ x₂ y : ℝ) :
    |jointExponentPotential X x₁ y - jointExponentPotential X x₂ y| ≤ |x₁ - x₂| := by
  simpa using jointExponentPotential_lipschitz hX hX_no x₁ y x₂ y

lemma jointExponentPotential_lipschitz_snd {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (x y₁ y₂ : ℝ) :
    |jointExponentPotential X x y₁ - jointExponentPotential X x y₂| ≤ |y₁ - y₂| := by
  simpa using jointExponentPotential_lipschitz hX hX_no x y₁ x y₂

/-- Continuity of `U_X : ℝ × ℝ → ℝ` (and hence on `[0, ∞)²`). -/
theorem continuous_jointExponentPotential {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X) :
    Continuous (fun p : ℝ × ℝ => jointExponentPotential X p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 3, by linarith only [hε], fun q hq => ?_⟩
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| ≤ dist q p := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |q.2 - p.2| ≤ dist q p := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hlip := jointExponentPotential_lipschitz hX hX_no q.1 q.2 p.1 p.2
  linarith only [h1, h2, hq, hlip, hε]

/-- **Global Uniform Convergence `U_{X, n} → U_X` on the Entire Nonnegative Quadrant `[0, ∞)²`**. -/
theorem tendstoUniformlyOn_finiteJointExponentPotential {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → ∀ x ≥ 0, ∀ y ≥ 0,
      |finiteJointExponentPotential X n x y - jointExponentPotential X x y| < ε := by
  let H : ℝ := max (stateExponentHorizon (X 0)) (stateExponentHorizon (X 1)) + 1
  have hH_pos : 0 < H := by
    have h0 := stateExponentHorizon_nonneg (X 0)
    have hle : 0 ≤ max (stateExponentHorizon (X 0)) (stateExponentHorizon (X 1)) :=
      le_trans h0 (le_max_left _ _)
    dsimp [H]; linarith only [hle]
  let M : ℕ := Nat.ceil (6 * H / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let δ : ℝ := H / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos hH_pos hM_real_pos
  have hδ_lt : δ < ε / 6 := by
    dsimp [δ]
    rw [div_lt_iff₀ hM_real_pos]
    have hceil_lt : (Nat.ceil (6 * H / ε) : ℝ) < (M : ℝ) := by
      dsimp [M]; push_cast; linarith
    have h1 : 6 * H / ε < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  have hex_grid : ∀ g : Fin (M + 1) × Fin (M + 1),
      ∃ N_g : ℕ, 1 ≤ N_g ∧ ∀ n ≥ N_g,
        |finiteJointExponentPotential X n ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) -
          jointExponentPotential X ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ)| < ε / 3 :=
    fun g => tendsto_pointwise_finiteJointExponentPotential hX hX_no
      ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) (by linarith only [hε])
  choose N_grid hN_ge1 hN_bound using hex_grid
  let N₀ : ℕ := Finset.univ.sup N_grid + 1
  have hN₀_ge1 : 1 ≤ N₀ := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨N₀, hN₀_ge1, fun n hn x hx y hy => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀_ge1 hn
  let x' := min x (stateExponentHorizon (X 0))
  let y' := min y (stateExponentHorizon (X 1))
  have hx'_nn : 0 ≤ x' := le_min hx (stateExponentHorizon_nonneg (X 0))
  have hy'_nn : 0 ≤ y' := le_min hy (stateExponentHorizon_nonneg (X 1))
  have hx'_le_H : x' ≤ H := by
    have h1 : x' ≤ stateExponentHorizon (X 0) := min_le_right _ _
    have h2 : stateExponentHorizon (X 0) ≤ max (stateExponentHorizon (X 0)) (stateExponentHorizon (X 1)) :=
      le_max_left _ _
    dsimp [H]; linarith only [h1, h2]
  have hy'_le_H : y' ≤ H := by
    have h1 : y' ≤ stateExponentHorizon (X 1) := min_le_right _ _
    have h2 : stateExponentHorizon (X 1) ≤ max (stateExponentHorizon (X 0)) (stateExponentHorizon (X 1)) :=
      le_max_right _ _
    dsimp [H]; linarith only [h1, h2]
  let kx : ℕ := Nat.floor (x' / δ)
  let ky : ℕ := Nat.floor (y' / δ)
  have hkx_lt : kx < M + 1 := by
    have hle_M : kx ≤ M := by
      have hdiv_le : x' / δ ≤ (M : ℝ) := by
        dsimp [δ]
        rw [div_div_eq_mul_div, div_le_iff₀ hH_pos]
        nlinarith only [hx'_le_H, hM_real_pos]
      exact Nat.floor_le_of_le hdiv_le
    omega
  have hky_lt : ky < M + 1 := by
    have hle_M : ky ≤ M := by
      have hdiv_le : y' / δ ≤ (M : ℝ) := by
        dsimp [δ]
        rw [div_div_eq_mul_div, div_le_iff₀ hH_pos]
        nlinarith only [hy'_le_H, hM_real_pos]
      exact Nat.floor_le_of_le hdiv_le
    omega
  let g : Fin (M + 1) × Fin (M + 1) := (⟨kx, hkx_lt⟩, ⟨ky, hky_lt⟩)
  have hx_dist : |x' - (g.1 : ℕ) * δ| ≤ δ := by
    dsimp [g]
    have h1 : (kx : ℝ) ≤ x' / δ := Nat.floor_le (div_nonneg hx'_nn (le_of_lt hδ_pos))
    have h2 : x' / δ < (kx : ℝ) + 1 := Nat.lt_floor_add_one (x' / δ)
    have hm1 := (le_div_iff₀ hδ_pos).mp h1
    have hm2 := (div_lt_iff₀ hδ_pos).mp h2
    rw [abs_le]
    constructor <;> linarith only [hm1, hm2, hδ_pos]
  have hy_dist : |y' - (g.2 : ℕ) * δ| ≤ δ := by
    dsimp [g]
    have h1 : (ky : ℝ) ≤ y' / δ := Nat.floor_le (div_nonneg hy'_nn (le_of_lt hδ_pos))
    have h2 : y' / δ < (ky : ℝ) + 1 := Nat.lt_floor_add_one (y' / δ)
    have hm1 := (le_div_iff₀ hδ_pos).mp h1
    have hm2 := (div_lt_iff₀ hδ_pos).mp h2
    rw [abs_le]
    constructor <;> linarith only [hm1, hm2, hδ_pos]
  have hn_ge_g : N_grid g ≤ n := by
    have hsup : N_grid g ≤ Finset.univ.sup N_grid := Finset.le_sup (Finset.mem_univ g)
    dsimp [N₀] at hn
    omega
  have hgrid := hN_bound g n hn_ge_g
  have hlip_n := finiteJointExponentPotential_lipschitz hX hX_no hn1
    x' y' ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ)
  have hlip_inf := jointExponentPotential_lipschitz hX hX_no
    ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) x' y'
  rw [abs_sub_comm ((g.1 : ℕ) * δ) x', abs_sub_comm ((g.2 : ℕ) * δ) y'] at hlip_inf
  rw [finiteJointExponentPotential_eq_min_horizon hX n x y,
      jointExponentPotential_eq_min_horizon hX x y]
  change |finiteJointExponentPotential X n x' y' - jointExponentPotential X x' y'| < ε
  have htri : |finiteJointExponentPotential X n x' y' - jointExponentPotential X x' y'| ≤
      |finiteJointExponentPotential X n x' y' -
        finiteJointExponentPotential X n ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ)| +
      |finiteJointExponentPotential X n ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) -
        jointExponentPotential X ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ)| +
      |jointExponentPotential X ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) -
        jointExponentPotential X x' y'| := by
    have hsplit : finiteJointExponentPotential X n x' y' - jointExponentPotential X x' y' =
        (finiteJointExponentPotential X n x' y' -
          finiteJointExponentPotential X n ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ)) +
        (finiteJointExponentPotential X n ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) -
          jointExponentPotential X ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ)) +
        (jointExponentPotential X ((g.1 : ℕ) * δ) ((g.2 : ℕ) * δ) -
          jointExponentPotential X x' y') := by ring
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) (le_refl _))
  linarith only [htri, hlip_n, hlip_inf, hgrid, hx_dist, hy_dist, hδ_lt]

/-- **Joint Convexity of `U_X`** on `[0, ∞)²` (`ConvexOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0)`). -/
theorem convexOn_jointExponentPotential {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X) :
    ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ => jointExponentPotential X p.1 p.2) := by
  -- First prove rational-weight convexity for `1 ≤ a, 1 ≤ b` on ALL `(x₁, y₁), (x₂, y₂) : ℝ²`!
  have hrat : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ (x₁ y₁ x₂ y₂ : ℝ),
      jointExponentPotential X
        (((a : ℝ) * x₁ + (b : ℝ) * x₂) / ((a + b : ℕ) : ℝ))
        (((a : ℝ) * y₁ + (b : ℝ) * y₂) / ((a + b : ℕ) : ℝ)) ≤
      ((a : ℝ) / ((a + b : ℕ) : ℝ)) * jointExponentPotential X x₁ y₁ +
      ((b : ℝ) / ((a + b : ℕ) : ℝ)) * jointExponentPotential X x₂ y₂ := by
    intro a b ha hb x₁ y₁ x₂ y₂
    by_contra hnot
    let Δ : ℝ := jointExponentPotential X
        (((a : ℝ) * x₁ + (b : ℝ) * x₂) / ((a + b : ℕ) : ℝ))
        (((a : ℝ) * y₁ + (b : ℝ) * y₂) / ((a + b : ℕ) : ℝ)) -
      (((a : ℝ) / ((a + b : ℕ) : ℝ)) * jointExponentPotential X x₁ y₁ +
       ((b : ℝ) / ((a + b : ℕ) : ℝ)) * jointExponentPotential X x₂ y₂)
    have hΔ_pos : 0 < Δ := sub_pos.mpr (not_le.mp hnot)
    rcases tendsto_pointwise_finiteJointExponentPotential hX hX_no x₁ y₁ (by linarith only [hΔ_pos] : 0 < Δ / 3) with
      ⟨N₁, _, hN₁⟩
    rcases tendsto_pointwise_finiteJointExponentPotential hX hX_no x₂ y₂ (by linarith only [hΔ_pos] : 0 < Δ / 3) with
      ⟨N₂, _, hN₂⟩
    let k : ℕ := max N₁ N₂ + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hka1 : 1 ≤ k * a := by simpa using Nat.mul_le_mul hk1 ha
    have hkb1 : 1 ≤ k * b := by simpa using Nat.mul_le_mul hk1 hb
    have hka_ge : N₁ ≤ k * a := by
      have h1 : N₁ ≤ k := le_trans (le_max_left _ _) (Nat.le_succ _)
      calc N₁ = N₁ * 1 := (Nat.mul_one N₁).symm
        _ ≤ k * a := Nat.mul_le_mul h1 ha
    have hkb_ge : N₂ ≤ k * b := by
      have h2 : N₂ ≤ k := le_trans (le_max_right _ _) (Nat.le_succ _)
      calc N₂ = N₂ * 1 := (Nat.mul_one N₂).symm
        _ ≤ k * b := Nat.mul_le_mul h2 hb
    have hsub := finiteJointExponentPotential_joint_subadd hX hX_no hka1 hkb1 x₁ y₁ x₂ y₂
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hkab_pos : (0 : ℝ) < ((k * a + k * b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hab_ne : ((a + b : ℕ) : ℝ) ≠ 0 := ne_of_gt hab_pos
    have hkab_eq : ((k * a + k * b : ℕ) : ℝ) = (k : ℝ) * ((a + b : ℕ) : ℝ) := by
      push_cast; ring
    have hx_id : (((k * a : ℕ) : ℝ) * x₁ + ((k * b : ℕ) : ℝ) * x₂) /
        ((k * a + k * b : ℕ) : ℝ) =
        ((a : ℝ) * x₁ + (b : ℝ) * x₂) / ((a + b : ℕ) : ℝ) := by
      rw [hkab_eq]; push_cast; field_simp [hk_ne, hab_ne]
    have hy_id : (((k * a : ℕ) : ℝ) * y₁ + ((k * b : ℕ) : ℝ) * y₂) /
        ((k * a + k * b : ℕ) : ℝ) =
        ((a : ℝ) * y₁ + (b : ℝ) * y₂) / ((a + b : ℕ) : ℝ) := by
      rw [hkab_eq]; push_cast; field_simp [hk_ne, hab_ne]
    rw [hx_id, hy_id] at hsub
    have hdiv := (le_div_iff₀' hkab_pos).mpr hsub
    have hrhs_div :
        (((k * a : ℕ) : ℝ) * finiteJointExponentPotential X (k * a) x₁ y₁ +
         ((k * b : ℕ) : ℝ) * finiteJointExponentPotential X (k * b) x₂ y₂) /
          ((k * a + k * b : ℕ) : ℝ) =
        ((a : ℝ) / ((a + b : ℕ) : ℝ)) * finiteJointExponentPotential X (k * a) x₁ y₁ +
        ((b : ℝ) / ((a + b : ℕ) : ℝ)) * finiteJointExponentPotential X (k * b) x₂ y₂ := by
      rw [hkab_eq]; push_cast; field_simp [hk_ne, hab_ne]
    rw [hrhs_div] at hdiv
    have hlow_kab := (jointExponentPotential_le_finite hX hX_no
      (by omega : 1 ≤ k * a + k * b)
      (((a : ℝ) * x₁ + (b : ℝ) * x₂) / ((a + b : ℕ) : ℝ))
      (((a : ℝ) * y₁ + (b : ℝ) * y₂) / ((a + b : ℕ) : ℝ))).2
    have he₁ := (abs_lt.mp (hN₁ (k * a) hka_ge)).2
    have he₂ := (abs_lt.mp (hN₂ (k * b) hkb_ge)).2
    have hw1_nn : 0 ≤ (a : ℝ) / ((a + b : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg a) (le_of_lt hab_pos)
    have hw2_nn : 0 ≤ (b : ℝ) / ((a + b : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg b) (le_of_lt hab_pos)
    have hw_sum : (a : ℝ) / ((a + b : ℕ) : ℝ) + (b : ℝ) / ((a + b : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add]; exact div_self hab_ne
    have hcomb :
        ((a : ℝ) / ((a + b : ℕ) : ℝ)) * finiteJointExponentPotential X (k * a) x₁ y₁ +
        ((b : ℝ) / ((a + b : ℕ) : ℝ)) * finiteJointExponentPotential X (k * b) x₂ y₂ ≤
        ((a : ℝ) / ((a + b : ℕ) : ℝ)) * jointExponentPotential X x₁ y₁ +
        ((b : ℝ) / ((a + b : ℕ) : ℝ)) * jointExponentPotential X x₂ y₂ + Δ / 3 := by
      have hm1 := mul_le_mul_of_nonneg_left (le_of_lt he₁) hw1_nn
      have hm2 := mul_le_mul_of_nonneg_left (le_of_lt he₂) hw2_nn
      rw [mul_sub] at hm1 hm2
      have hsum_Δ :
          ((a : ℝ) / ((a + b : ℕ) : ℝ)) * (Δ / 3) +
          ((b : ℝ) / ((a + b : ℕ) : ℝ)) * (Δ / 3) = Δ / 3 := by
        rw [← add_mul, hw_sum, one_mul]
      linarith only [hm1, hm2, hsum_Δ]
    dsimp [Δ] at hΔ_pos
    linarith only [hlow_kab, hdiv, hcomb, hΔ_pos]
  -- Extend rational convexity to all real weights `α, β ≥ 0` with `α + β = 1` by `1`-Lipschitzness!
  refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), ?_⟩
  intro p₁ _ p₂ _ θ₁ θ₂ hθ₁ hθ₂ hθ_sum
  by_cases hθ₁0 : θ₁ = 0
  · subst hθ₁0
    have hθ₂1 : θ₂ = 1 := by linarith only [hθ_sum]
    subst hθ₂1
    simp
  · by_cases hθ₂0 : θ₂ = 0
    · subst hθ₂0
      have hθ₁1 : θ₁ = 1 := by linarith only [hθ_sum]
      subst hθ₁1
      simp
    · have hθ₁_pos : 0 < θ₁ := lt_of_le_of_ne hθ₁ (Ne.symm hθ₁0)
      have hθ₂_pos : 0 < θ₂ := lt_of_le_of_ne hθ₂ (Ne.symm hθ₂0)
      by_contra hnot
      let η : ℝ := jointExponentPotential X (θ₁ * p₁.1 + θ₂ * p₂.1) (θ₁ * p₁.2 + θ₂ * p₂.2) -
        (θ₁ * jointExponentPotential X p₁.1 p₁.2 + θ₂ * jointExponentPotential X p₂.1 p₂.2)
      have hη_pos : 0 < η := sub_pos.mpr (not_le.mp hnot)
      let L_bound : ℝ := |p₁.1 - p₂.1| + |p₁.2 - p₂.2| +
        |jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2| + 1
      have hL_pos : 0 < L_bound := by
        have h1 := abs_nonneg (p₁.1 - p₂.1)
        have h2 := abs_nonneg (p₁.2 - p₂.2)
        have h3 := abs_nonneg (jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2)
        dsimp [L_bound]; linarith only [h1, h2, h3]
      let M : ℕ := max (max (Nat.ceil (1 / θ₁) + 2) (Nat.ceil (1 / θ₂) + 2))
        (Nat.ceil (2 * L_bound / η) + 2)
      have hM_ge2 : 2 ≤ M := le_trans (by omega : 2 ≤ Nat.ceil (2 * L_bound / η) + 2)
        (le_max_right _ _)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      let a : ℕ := Nat.floor (θ₁ * (M : ℝ))
      have ha_ge1 : 1 ≤ a := by
        have h1 : 1 / θ₁ < (M : ℝ) := by
          have hc : (Nat.ceil (1 / θ₁) : ℝ) < (M : ℝ) := by
            have hn : Nat.ceil (1 / θ₁) + 2 ≤ M :=
              le_trans (le_max_left _ _) (le_max_left _ _)
            exact_mod_cast (by omega : Nat.ceil (1 / θ₁) < M)
          exact lt_of_le_of_lt (Nat.le_ceil _) hc
        have h2 : ((1 : ℕ) : ℝ) ≤ θ₁ * (M : ℝ) := by
          simpa using le_of_lt ((div_lt_iff₀' hθ₁_pos).mp h1)
        exact Nat.le_floor h2
      have ha_lt_M : a < M := by
        have h1 : 1 / θ₂ < (M : ℝ) := by
          have hc : (Nat.ceil (1 / θ₂) : ℝ) < (M : ℝ) := by
            have hn : Nat.ceil (1 / θ₂) + 2 ≤ M :=
              le_trans (le_max_right _ _) (le_max_left _ _)
            exact_mod_cast (by omega : Nat.ceil (1 / θ₂) < M)
          exact lt_of_le_of_lt (Nat.le_ceil _) hc
        have h2 : 1 < θ₂ * (M : ℝ) := (div_lt_iff₀' hθ₂_pos).mp h1
        have h3 : θ₁ * (M : ℝ) < (M : ℝ) - 1 := by nlinarith only [hθ_sum, h2]
        have h4 : (a : ℝ) ≤ θ₁ * (M : ℝ) := Nat.floor_le (mul_nonneg hθ₁ (le_of_lt hM_pos))
        have h5 : (a : ℝ) < (M : ℝ) := by linarith only [h3, h4]
        exact_mod_cast h5
      let b : ℕ := M - a
      have hb_ge1 : 1 ≤ b := by dsimp [b]; omega
      have hab_eq : a + b = M := by dsimp [b]; omega
      let t : ℝ := (a : ℝ) / (M : ℝ)
      have ht_sub : (b : ℝ) / (M : ℝ) = 1 - t := by
        have hcast : (a : ℝ) + (b : ℝ) = (M : ℝ) := by exact_mod_cast hab_eq
        dsimp [t]; field_simp [hM_ne]; linarith only [hcast]
      have ht_dist : |t - θ₁| ≤ 1 / (M : ℝ) := by
        have h1 : (a : ℝ) ≤ θ₁ * (M : ℝ) := Nat.floor_le (mul_nonneg hθ₁ (le_of_lt hM_pos))
        have h2 : θ₁ * (M : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [t]
        rw [abs_le]
        constructor
        · have hd1 : θ₁ - 1 / (M : ℝ) ≤ (a : ℝ) / (M : ℝ) := by
            have hdiv : (θ₁ * (M : ℝ) - 1) / (M : ℝ) ≤ (a : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [h2]) (le_of_lt hM_pos)
            have heq : (θ₁ * (M : ℝ) - 1) / (M : ℝ) = θ₁ - 1 / (M : ℝ) := by
              rw [sub_div, mul_div_cancel_right₀ _ hM_ne]
            linarith only [hdiv, heq]
          linarith only [hd1]
        · have hd2 : (a : ℝ) / (M : ℝ) ≤ θ₁ := (div_le_iff₀ hM_pos).mpr h1
          have h1M_nn : 0 ≤ 1 / (M : ℝ) := div_nonneg zero_le_one (le_of_lt hM_pos)
          linarith only [hd2, h1M_nn]
      have hrat_ab := hrat a b ha_ge1 hb_ge1 p₁.1 p₁.2 p₂.1 p₂.2
      rw [hab_eq] at hrat_ab
      have hx_eq : ((a : ℝ) * p₁.1 + (b : ℝ) * p₂.1) / (M : ℝ) =
          t * p₁.1 + (1 - t) * p₂.1 := by
        rw [add_div, mul_div_right_comm, mul_div_right_comm, ht_sub]
      have hy_eq : ((a : ℝ) * p₁.2 + (b : ℝ) * p₂.2) / (M : ℝ) =
          t * p₁.2 + (1 - t) * p₂.2 := by
        rw [add_div, mul_div_right_comm, mul_div_right_comm, ht_sub]
      rw [hx_eq, hy_eq, ht_sub] at hrat_ab
      change jointExponentPotential X (t * p₁.1 + (1 - t) * p₂.1) (t * p₁.2 + (1 - t) * p₂.2) ≤
        t * jointExponentPotential X p₁.1 p₁.2 + (1 - t) * jointExponentPotential X p₂.1 p₂.2 at hrat_ab
      have hθ₂_eq : θ₂ = 1 - θ₁ := by linarith only [hθ_sum]
      have hlip_pt := jointExponentPotential_lipschitz hX hX_no
        (θ₁ * p₁.1 + θ₂ * p₂.1) (θ₁ * p₁.2 + θ₂ * p₂.2)
        (t * p₁.1 + (1 - t) * p₂.1) (t * p₁.2 + (1 - t) * p₂.2)
      have hx_diff : |(θ₁ * p₁.1 + θ₂ * p₂.1) - (t * p₁.1 + (1 - t) * p₂.1)| =
          |t - θ₁| * |p₁.1 - p₂.1| := by
        rw [hθ₂_eq]
        have h : (θ₁ * p₁.1 + (1 - θ₁) * p₂.1) - (t * p₁.1 + (1 - t) * p₂.1) =
            -(t - θ₁) * (p₁.1 - p₂.1) := by ring
        rw [h, abs_mul, abs_neg]
      have hy_diff : |(θ₁ * p₁.2 + θ₂ * p₂.2) - (t * p₁.2 + (1 - t) * p₂.2)| =
          |t - θ₁| * |p₁.2 - p₂.2| := by
        rw [hθ₂_eq]
        have h : (θ₁ * p₁.2 + (1 - θ₁) * p₂.2) - (t * p₁.2 + (1 - t) * p₂.2) =
            -(t - θ₁) * (p₁.2 - p₂.2) := by ring
        rw [h, abs_mul, abs_neg]
      have hval_diff :
          |(t * jointExponentPotential X p₁.1 p₁.2 + (1 - t) * jointExponentPotential X p₂.1 p₂.2) -
           (θ₁ * jointExponentPotential X p₁.1 p₁.2 + θ₂ * jointExponentPotential X p₂.1 p₂.2)| =
          |t - θ₁| * |jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2| := by
        rw [hθ₂_eq]
        have h : (t * jointExponentPotential X p₁.1 p₁.2 + (1 - t) * jointExponentPotential X p₂.1 p₂.2) -
            (θ₁ * jointExponentPotential X p₁.1 p₁.2 + (1 - θ₁) * jointExponentPotential X p₂.1 p₂.2) =
            (t - θ₁) * (jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2) := by ring
        rw [h, abs_mul]
      have h1M_small : (1 / (M : ℝ)) * L_bound < η / 2 := by
        have h1 : 2 * L_bound / η < (M : ℝ) := by
          have hc : (Nat.ceil (2 * L_bound / η) : ℝ) < (M : ℝ) := by
            have hn : Nat.ceil (2 * L_bound / η) + 2 ≤ M := le_max_right _ _
            exact_mod_cast (by omega : Nat.ceil (2 * L_bound / η) < M)
          exact lt_of_le_of_lt (Nat.le_ceil _) hc
        have h2 := (div_lt_iff₀ hη_pos).mp h1
        rw [one_div_mul_eq_div, div_lt_iff₀ hM_pos]
        nlinarith only [h2]
      have htot_err : |t - θ₁| *
          (|p₁.1 - p₂.1| + |p₁.2 - p₂.2| +
            |jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2|) ≤
          (1 / (M : ℝ)) * L_bound := by
        have hsum_nn : 0 ≤ |p₁.1 - p₂.1| + |p₁.2 - p₂.2| +
            |jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2| :=
          add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        have hsum_le : |p₁.1 - p₂.1| + |p₁.2 - p₂.2| +
            |jointExponentPotential X p₁.1 p₁.2 - jointExponentPotential X p₂.1 p₂.2| ≤ L_bound := by
          dsimp [L_bound]; linarith
        exact mul_le_mul ht_dist hsum_le hsum_nn (div_nonneg zero_le_one (le_of_lt hM_pos))
      have he1 := (abs_le.mp hlip_pt).2
      have he2 := (abs_le.mp (le_of_eq hval_diff)).2
      rw [hx_diff, hy_diff] at he1
      dsimp [η] at hη_pos
      have hgoal_le : jointExponentPotential X (θ₁ * p₁.1 + θ₂ * p₂.1) (θ₁ * p₁.2 + θ₂ * p₂.2) ≤
          θ₁ * jointExponentPotential X p₁.1 p₁.2 + θ₂ * jointExponentPotential X p₂.1 p₂.2 + η / 2 := by
        nlinarith only [hrat_ab, he1, he2, htot_err, h1M_small]
      have hprod_pt : (θ₁ • p₁ + θ₂ • p₂).1 = θ₁ * p₁.1 + θ₂ * p₂.1 ∧
          (θ₁ • p₁ + θ₂ • p₂).2 = θ₁ * p₁.2 + θ₂ * p₂.2 := ⟨rfl, rfl⟩
      linarith only [hgoal_le, hη_pos]

/-! ## 4. Complete Two-Way Legendre–Fenchel Spectral Duality, Boundary Identities & Data Processing -/

private lemma log_succ_div_le_four_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith only [hn_pos]
  have hexp_half : Real.exp (Real.log ((n + 1 : ℕ) : ℝ) / 2) =
      Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have hsq : (Real.exp (Real.log ((n + 1 : ℕ) : ℝ) / 2)) ^ 2 = ((n + 1 : ℕ) : ℝ) := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn1_pos]
    calc
      Real.exp (Real.log ((n + 1 : ℕ) : ℝ) / 2)
          = Real.sqrt ((Real.exp (Real.log ((n + 1 : ℕ) : ℝ) / 2)) ^ 2) :=
            (Real.sqrt_sq (le_of_lt (Real.exp_pos _))).symm
      _ = Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [hsq]
  have h1 := Real.add_one_le_exp (Real.log ((n + 1 : ℕ) : ℝ) / 2)
  rw [hexp_half] at h1
  have hrt_le : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hle4 : ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      push_cast; linarith only [hn_ge1]
    calc
      Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt hle4
      _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
    linarith only [h1, hrt_le]
  have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hn_pos)
  refine le_trans hdiv ?_
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have heq : 4 * Real.sqrt (n : ℝ) / (n : ℝ) = 4 / Real.sqrt (n : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt hrt_pos)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    nlinarith only [hsq]
  exact le_of_eq heq

/-- **Second Legendre–Fenchel Duality Theorem**:
    for all `0 ≤ u, v ≤ 1`,
    `g_X(u, v) = inf_{x, y ≥ 0} {U_X(x, y) + u x + v y}`. -/
theorem spectralLogMoment_eq_legendre_inf {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    spectralLogMoment X u v =
      sInf { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0, val = jointExponentPotential X x y + u * x + v * y } := by
  let I_val : ℝ :=
    sInf { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0, val = jointExponentPotential X x y + u * x + v * y }
  have hb_I : BddBelow { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0,
      val = jointExponentPotential X x y + u * x + v * y } := by
    refine ⟨0, ?_⟩
    rintro val ⟨x, hx, y, hy, rfl⟩
    have h0 := (jointExponentPotential_le_finite hX hX_no (le_refl 1) x y).1
    nlinarith only [h0, hu0, hx, hv0, hy]
  have hne_I : { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0,
      val = jointExponentPotential X x y + u * x + v * y }.Nonempty :=
    ⟨jointExponentPotential X 0 0 + u * 0 + v * 0, 0, le_refl 0, 0, le_refl 0, rfl⟩
  -- Show `|spectralLogMoment X u v - I_val| < ε` for every `ε > 0`!
  by_contra hne
  let ε : ℝ := |spectralLogMoment X u v - I_val|
  have hε_pos : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases tendstoUniformlyOn_finiteJointExponentPotential hX hX_no
    (by linarith only [hε_pos] : 0 < ε / 3) with ⟨N₁, hN₁_ge1, hN₁⟩
  let C_dim : ℝ := 16 * ((d ^ 2 : ℕ) : ℝ) + 1
  have hC_pos : 0 < C_dim := by positivity
  let n : ℕ := max N₁ (Nat.ceil ((3 * C_dim / ε) ^ 2) + 1)
  have hn_ge1 : 1 ≤ n := le_trans hN₁_ge1 (le_max_left _ _)
  have hn_ge_N₁ : N₁ ≤ n := le_max_left _ _
  rcases experiment_compressed_spectral_sandwiches hX hX_no hn_ge1 with
    ⟨D_n, A_n, B_n, S, hDn_ge1, hDn_le, _, _, hsand_U, hsand_g⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn_ge1)
  have h4log_lt : 4 * Real.log (D_n : ℝ) / (n : ℝ) < ε / 3 := by
    have hDn_pos : (0 : ℝ) < (D_n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hDn_ge1)
    have hDn_cast : (D_n : ℝ) ≤ (((n + 1) ^ (d ^ 2) : ℕ) : ℝ) := by exact_mod_cast hDn_le
    have hlog_le : Real.log (D_n : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log hDn_pos hDn_cast
      rw [Nat.cast_pow, Real.log_pow] at h1
      exact h1
    have hdiv_le : 4 * Real.log (D_n : ℝ) / (n : ℝ) ≤ C_dim / Real.sqrt (n : ℝ) := by
      calc
        4 * Real.log (D_n : ℝ) / (n : ℝ)
            ≤ 4 * (((d ^ 2 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (le_of_lt hn_pos)
        _ = (4 * ((d ^ 2 : ℕ) : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by ring
        _ ≤ (4 * ((d ^ 2 : ℕ) : ℝ)) * (4 / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (log_succ_div_le_four_div_sqrt hn_ge1) (by positivity)
        _ = (16 * ((d ^ 2 : ℕ) : ℝ)) / Real.sqrt (n : ℝ) := by ring
        _ ≤ C_dim / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right (by dsimp [C_dim]; linarith) (Real.sqrt_nonneg _)
    have hrt_gt : 3 * C_dim / ε < Real.sqrt (n : ℝ) := by
      have hsq_lt : (3 * C_dim / ε) ^ 2 < (n : ℝ) := by
        have hc : (Nat.ceil ((3 * C_dim / ε) ^ 2) : ℝ) < (n : ℝ) := by
          have hn2 : Nat.ceil ((3 * C_dim / ε) ^ 2) + 1 ≤ n := le_max_right _ _
          exact_mod_cast hn2
        exact lt_of_le_of_lt (Nat.le_ceil _) hc
      have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      rwa [Real.sqrt_sq (le_of_lt (div_pos (by linarith only [hC_pos]) hε_pos))] at hrt
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hC_lt : C_dim / Real.sqrt (n : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ hrt_pos]
      have h1 := (div_lt_iff₀ hε_pos).mp hrt_gt
      nlinarith only [h1]
    exact lt_of_le_of_lt hdiv_le hC_lt
  have hdisc_leg := S.discreteEnvelope_legendre_inf hu0 hu1 hv0 hv1
  have hLn_nn : ∀ x y : ℝ, 0 ≤ S.discreteEnvelope x y := fun x y =>
    Finset.le_inf' S.posOverlap_nonempty _ fun ij hij =>
      add_nonneg (add_nonneg (S.overlapLog_nonneg ij hij) (le_max_right _ _)) (le_max_right _ _)
  have hb_L : BddBelow { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0,
      val = S.discreteEnvelope x y + u * x + v * y } := by
    refine ⟨0, ?_⟩
    rintro val ⟨x, hx, y, hy, rfl⟩
    have h0 := hLn_nn x y
    nlinarith only [h0, hu0, hx, hv0, hy]
  have hne_L : { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0,
      val = S.discreteEnvelope x y + u * x + v * y }.Nonempty :=
    ⟨S.discreteEnvelope 0 0 + u * 0 + v * 0, 0, le_refl 0, 0, le_refl 0, rfl⟩
  have hI_le_disc : I_val ≤ S.discreteMomentMin u v := by
    rw [← hdisc_leg]
    refine le_csInf hne_L ?_
    rintro val ⟨x, hx, y, hy, rfl⟩
    have hU_le_Un := (jointExponentPotential_le_finite hX hX_no hn_ge1 x y).2
    have hUn_le_L := (hsand_U x y).2
    have hI_le_U : I_val ≤ jointExponentPotential X x y + u * x + v * y :=
      csInf_le hb_I ⟨x, hx, y, hy, rfl⟩
    linarith only [hI_le_U, hU_le_Un, hUn_le_L]
  have hdisc_le_I : S.discreteMomentMin u v - 2 * ε / 3 ≤ I_val := by
    refine le_csInf hne_I ?_
    rintro val ⟨x, hx, y, hy, rfl⟩
    have hL_ge : S.discreteMomentMin u v ≤ S.discreteEnvelope x y + u * x + v * y := by
      rw [← hdisc_leg]
      exact csInf_le hb_L ⟨x, hx, y, hy, rfl⟩
    have hL_le_Un := (hsand_U x y).1
    have hUn_lt_U := (abs_lt.mp (hN₁ n hn_ge_N₁ x hx y hy)).2
    linarith only [hL_ge, hL_le_Un, hUn_lt_U, h4log_lt]
  have hg_sand := hsand_g u v hu0 hu1 hv0 hv1
  have hg_high : S.discreteMomentMin u v - spectralLogMoment X u v < ε / 3 :=
    lt_of_le_of_lt hg_sand.2 h4log_lt
  have habs_lt : |spectralLogMoment X u v - I_val| < ε := by
    rw [abs_lt]
    constructor <;> linarith only [hI_le_disc, hdisc_le_I, hg_sand.1, hg_high, hε_pos]
  dsimp [ε] at habs_lt
  exact lt_irrefl _ habs_lt

/-- Pointwise inequality `g_X(u, v) ≤ U_X(x, y) + u x + v y` on `[0, 1]² × [0, ∞)²`. -/
lemma spectralLogMoment_le_add_linear {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {u v x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    spectralLogMoment X u v ≤ jointExponentPotential X x y + u * x + v * y := by
  rw [spectralLogMoment_eq_legendre_inf hX hX_no hu0 hu1 hv0 hv1]
  have hb : BddBelow { val : ℝ | ∃ x' ≥ 0, ∃ y' ≥ 0,
      val = jointExponentPotential X x' y' + u * x' + v * y' } := by
    refine ⟨0, ?_⟩
    rintro val ⟨x', hx', y', hy', rfl⟩
    have h0 := (jointExponentPotential_le_finite hX hX_no (le_refl 1) x' y').1
    nlinarith only [h0, hu0, hx', hv0, hy']
  exact csInf_le hb ⟨x, hx, y, hy, rfl⟩

/-- **Joint Concavity of `g_X`** on `[0, 1]²` (`ConcaveOn ℝ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)`). -/
theorem concaveOn_spectralLogMoment {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun w : ℝ × ℝ => spectralLogMoment X w.1 w.2) := by
  refine ⟨(convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1), ?_⟩
  intro w₁ hw₁ w₂ hw₂ θ₁ θ₂ hθ₁ hθ₂ hθ_sum
  rcases hw₁ with ⟨⟨hu₁0, hu₁1⟩, ⟨hv₁0, hv₁1⟩⟩
  rcases hw₂ with ⟨⟨hu₂0, hu₂1⟩, ⟨hv₂0, hv₂1⟩⟩
  have huθ0 : 0 ≤ θ₁ * w₁.1 + θ₂ * w₂.1 := add_nonneg (mul_nonneg hθ₁ hu₁0) (mul_nonneg hθ₂ hu₂0)
  have huθ1 : θ₁ * w₁.1 + θ₂ * w₂.1 ≤ 1 := by nlinarith only [hθ₁, hθ₂, hθ_sum, hu₁1, hu₂1]
  have hvθ0 : 0 ≤ θ₁ * w₁.2 + θ₂ * w₂.2 := add_nonneg (mul_nonneg hθ₁ hv₁0) (mul_nonneg hθ₂ hv₂0)
  have hvθ1 : θ₁ * w₁.2 + θ₂ * w₂.2 ≤ 1 := by nlinarith only [hθ₁, hθ₂, hθ_sum, hv₁1, hv₂1]
  change θ₁ * spectralLogMoment X w₁.1 w₁.2 + θ₂ * spectralLogMoment X w₂.1 w₂.2 ≤
    spectralLogMoment X (θ₁ * w₁.1 + θ₂ * w₂.1) (θ₁ * w₁.2 + θ₂ * w₂.2)
  rw [spectralLogMoment_eq_legendre_inf hX hX_no huθ0 huθ1 hvθ0 hvθ1]
  refine le_csInf ⟨_, 0, le_refl 0, 0, le_refl 0, rfl⟩ ?_
  rintro val ⟨x, hx, y, hy, rfl⟩
  have h1 := spectralLogMoment_le_add_linear hX hX_no hu₁0 hu₁1 hv₁0 hv₁1 hx hy
  have h2 := spectralLogMoment_le_add_linear hX hX_no hu₂0 hu₂1 hv₂0 hv₂1 hx hy
  have hm1 := mul_le_mul_of_nonneg_left h1 hθ₁
  have hm2 := mul_le_mul_of_nonneg_left h2 hθ₂
  have hexp : θ₁ * (jointExponentPotential X x y + w₁.1 * x + w₁.2 * y) +
      θ₂ * (jointExponentPotential X x y + w₂.1 * x + w₂.2 * y) =
      (θ₁ + θ₂) * jointExponentPotential X x y +
        (θ₁ * w₁.1 + θ₂ * w₂.1) * x + (θ₁ * w₁.2 + θ₂ * w₂.2) * y := by ring
  rw [hθ_sum, one_mul] at hexp
  linarith only [hm1, hm2, hexp]

/-- Elementary 1D convex subgradient existence via infimum of right difference quotients
    (zero topological vector space typeclass synthesis). -/
private lemma exists_subderiv_1d {φ : ℝ → ℝ} {x₀ : ℝ}
    (hconv : ∀ x₁ x₂ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
      φ (θ₁ * x₁ + θ₂ * x₂) ≤ θ₁ * φ x₁ + θ₂ * φ x₂)
    (hlip_neg : ∀ k : ℝ, 0 < k → -k ≤ φ (x₀ + k) - φ x₀) :
    ∃ w : ℝ, ∀ x : ℝ, φ x₀ + w * x₀ ≤ φ x + w * x := by
  let S_R : Set ℝ := { s : ℝ | ∃ k > 0, s = (φ (x₀ + k) - φ x₀) / k }
  have hne : S_R.Nonempty := ⟨(φ (x₀ + 1) - φ x₀) / 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow S_R := by
    refine ⟨-1, ?_⟩
    rintro s ⟨k, hk, rfl⟩
    rw [le_div_iff₀ hk]
    have h1 := hlip_neg k hk
    linarith only [h1]
  let m : ℝ := sInf S_R
  refine ⟨-m, fun x => ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · let h : ℝ := x₀ - x
    have hh_pos : 0 < h := sub_pos.mpr hlt
    have hx_eq : x = x₀ - h := by dsimp [h]; ring
    have hleft_le_m : (φ x₀ - φ (x₀ - h)) / h ≤ m := by
      refine le_csInf hne ?_
      rintro s ⟨k, hk, rfl⟩
      have hhk_pos : 0 < h + k := add_pos hh_pos hk
      let θ₁ : ℝ := k / (h + k)
      let θ₂ : ℝ := h / (h + k)
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (le_of_lt hk) (le_of_lt hhk_pos)
      have hθ₂ : 0 ≤ θ₂ := div_nonneg (le_of_lt hh_pos) (le_of_lt hhk_pos)
      have hθ_sum : θ₁ + θ₂ = 1 := by
        dsimp [θ₁, θ₂]; rw [← add_div, add_comm k h]; exact div_self (ne_of_gt hhk_pos)
      have hpt : θ₁ * (x₀ - h) + θ₂ * (x₀ + k) = x₀ := by
        dsimp [θ₁, θ₂]; field_simp [ne_of_gt hhk_pos]; ring
      have hc := hconv (x₀ - h) (x₀ + k) θ₁ θ₂ hθ₁ hθ₂ hθ_sum
      rw [hpt] at hc
      have hcm := mul_le_mul_of_nonneg_left hc (le_of_lt hhk_pos)
      have hrhs : (h + k) * (θ₁ * φ (x₀ - h) + θ₂ * φ (x₀ + k)) =
          k * φ (x₀ - h) + h * φ (x₀ + k) := by
        dsimp [θ₁, θ₂]; field_simp [ne_of_gt hhk_pos]
      rw [hrhs] at hcm
      have hcross : k * (φ x₀ - φ (x₀ - h)) ≤ h * (φ (x₀ + k) - φ x₀) := by
        nlinarith only [hcm]
      rw [div_le_div_iff₀ hh_pos hk]
      nlinarith only [hcross]
    have hm1 := (div_le_iff₀ hh_pos).mp hleft_le_m
    rw [hx_eq]
    nlinarith only [hm1]
  · exact le_refl _
  · let k : ℝ := x - x₀
    have hk_pos : 0 < k := sub_pos.mpr hgt
    have hx_eq : x = x₀ + k := by dsimp [k]; ring
    have hm_le : m ≤ (φ (x₀ + k) - φ x₀) / k := csInf_le hbdd ⟨k, hk_pos, rfl⟩
    have hm1 := (le_div_iff₀ hk_pos).mp hm_le
    rw [hx_eq]
    nlinarith only [hm1]

/-- **First Legendre–Fenchel Duality Theorem (with Attainment on `[0, 1]²`)**:
    for all `x₀ ≥ 0, y₀ ≥ 0`,
    `U_X(x₀, y₀) = sup_{0 ≤ u, v ≤ 1} {g_X(u, v) - u x₀ - v y₀}` and the supremum is attained. -/
theorem jointExponentPotential_eq_legendre_sup_and_attained {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) :
    (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      jointExponentPotential X x₀ y₀ = spectralLogMoment X u v - u * x₀ - v * y₀) ∧
    jointExponentPotential X x₀ y₀ =
      sSup { val : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        val = spectralLogMoment X u v - u * x₀ - v * y₀ } := by
  -- Full-plane convex Lipschitz extension `extU(x, y) = U_X(x_+, y_+) + (-x)_+ + (-y)_+`
  let extU : ℝ × ℝ → ℝ := fun p =>
    jointExponentPotential X (max p.1 0) (max p.2 0) + max (-p.1) 0 + max (-p.2) 0
  have hextU_nonneg_quad : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      extU (x, y) = jointExponentPotential X x y := by
    intro x y hx hy
    dsimp [extU]
    rw [max_eq_left hx, max_eq_left hy,
      max_eq_right (neg_nonpos.mpr hx), max_eq_right (neg_nonpos.mpr hy),
      add_zero, add_zero]
  have hmax_id : ∀ t : ℝ, max t 0 - max (-t) 0 = t := by
    intro t
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
  have hextU_conv : ∀ p₁ p₂ : ℝ × ℝ, ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
      extU (θ₁ * p₁.1 + θ₂ * p₂.1, θ₁ * p₁.2 + θ₂ * p₂.2) ≤
        θ₁ * extU p₁ + θ₂ * extU p₂ := by
    intro p₁ p₂ θ₁ θ₂ hθ₁ hθ₂ hθ_sum
    let xθ := θ₁ * p₁.1 + θ₂ * p₂.1
    let yθ := θ₁ * p₁.2 + θ₂ * p₂.2
    let xm := θ₁ * max p₁.1 0 + θ₂ * max p₂.1 0
    let ym := θ₁ * max p₁.2 0 + θ₂ * max p₂.2 0
    have hxm_ge : max xθ 0 ≤ xm := by
      refine max_le ?_ (add_nonneg (mul_nonneg hθ₁ (le_max_right _ _)) (mul_nonneg hθ₂ (le_max_right _ _)))
      dsimp [xθ, xm]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₁)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₂)
    have hym_ge : max yθ 0 ≤ ym := by
      refine max_le ?_ (add_nonneg (mul_nonneg hθ₁ (le_max_right _ _)) (mul_nonneg hθ₂ (le_max_right _ _)))
      dsimp [yθ, ym]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₁)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₂)
    have hδx_eq : xm - max xθ 0 =
        θ₁ * max (-p₁.1) 0 + θ₂ * max (-p₂.1) 0 - max (-xθ) 0 := by
      have hm1 := congrArg (θ₁ * ·) (hmax_id p₁.1)
      have hm2 := congrArg (θ₂ * ·) (hmax_id p₂.1)
      have h3 := hmax_id xθ
      change θ₁ * (max p₁.1 0 - max (-p₁.1) 0) = θ₁ * p₁.1 at hm1
      change θ₂ * (max p₂.1 0 - max (-p₂.1) 0) = θ₂ * p₂.1 at hm2
      rw [mul_sub] at hm1 hm2
      dsimp [xm, xθ] at h3 ⊢
      linarith only [hm1, hm2, h3]
    have hδy_eq : ym - max yθ 0 =
        θ₁ * max (-p₁.2) 0 + θ₂ * max (-p₂.2) 0 - max (-yθ) 0 := by
      have hm1 := congrArg (θ₁ * ·) (hmax_id p₁.2)
      have hm2 := congrArg (θ₂ * ·) (hmax_id p₂.2)
      have h3 := hmax_id yθ
      change θ₁ * (max p₁.2 0 - max (-p₁.2) 0) = θ₁ * p₁.2 at hm1
      change θ₂ * (max p₂.2 0 - max (-p₂.2) 0) = θ₂ * p₂.2 at hm2
      rw [mul_sub] at hm1 hm2
      dsimp [ym, yθ] at h3 ⊢
      linarith only [hm1, hm2, h3]
    have hlip := (abs_le.mp (jointExponentPotential_lipschitz hX hX_no
      (max xθ 0) (max yθ 0) xm ym)).2
    rw [abs_of_nonpos (sub_nonpos.mpr hxm_ge), abs_of_nonpos (sub_nonpos.mpr hym_ge)] at hlip
    have hconvU := (convexOn_jointExponentPotential hX hX_no).2
      (show (max p₁.1 0, max p₁.2 0) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) from
        ⟨le_max_right _ _, le_max_right _ _⟩)
      (show (max p₂.1 0, max p₂.2 0) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) from
        ⟨le_max_right _ _, le_max_right _ _⟩)
      hθ₁ hθ₂ hθ_sum
    change jointExponentPotential X xm ym ≤
      θ₁ * jointExponentPotential X (max p₁.1 0) (max p₁.2 0) +
      θ₂ * jointExponentPotential X (max p₂.1 0) (max p₂.2 0) at hconvU
    dsimp [extU]
    change jointExponentPotential X (max xθ 0) (max yθ 0) + max (-xθ) 0 + max (-yθ) 0 ≤
      θ₁ * (jointExponentPotential X (max p₁.1 0) (max p₁.2 0) + max (-p₁.1) 0 + max (-p₁.2) 0) +
      θ₂ * (jointExponentPotential X (max p₂.1 0) (max p₂.2 0) + max (-p₂.1) 0 + max (-p₂.2) 0)
    linarith only [hlip, hconvU, hδx_eq, hδy_eq]
  have hextU_step_y : ∀ x y k : ℝ, 0 < k → -k ≤ extU (x, y + k) - extU (x, y) := by
    intro x y k hk
    have hm_ge : max y 0 ≤ max (y + k) 0 := max_le_max (by linarith only [hk]) (le_refl 0)
    have hlip := (abs_le.mp (jointExponentPotential_lipschitz_snd hX hX_no (max x 0)
      (max y 0) (max (y + k) 0))).2
    rw [abs_of_nonpos (sub_nonpos.mpr hm_ge)] at hlip
    have hid1 := hmax_id y
    have hid2 := hmax_id (y + k)
    dsimp [extU]
    linarith only [hlip, hid1, hid2]
  -- Step 1: 1D subgradient `u` along `x` at `(x₀, y₀)`
  rcases exists_subderiv_1d (φ := fun x => extU (x, y₀)) (x₀ := x₀)
      (fun x₁ x₂ θ₁ θ₂ h1 h2 hs => by
        have hy : θ₁ * y₀ + θ₂ * y₀ = y₀ := by
          calc θ₁ * y₀ + θ₂ * y₀ = (θ₁ + θ₂) * y₀ := by ring
            _ = y₀ := by rw [hs, one_mul]
        simpa [hy] using hextU_conv (x₁, y₀) (x₂, y₀) θ₁ θ₂ h1 h2 hs)
      (fun k hk => by
        rw [hextU_nonneg_quad hx₀ hy₀, hextU_nonneg_quad (by linarith only [hx₀, hk]) hy₀]
        have hlip := (abs_le.mp (jointExponentPotential_lipschitz_fst hX hX_no x₀ (x₀ + k) y₀)).2
        rw [show x₀ - (x₀ + k) = -k by ring, abs_neg, abs_of_pos hk] at hlip
        linarith only [hlip]) with ⟨u, hu_line⟩
  have hext0 : extU (x₀, y₀) = jointExponentPotential X x₀ y₀ := hextU_nonneg_quad hx₀ hy₀
  have hu0 : 0 ≤ u := by
    have h1 := hu_line (x₀ + 1)
    rw [hext0, hextU_nonneg_quad (by linarith only [hx₀]) hy₀] at h1
    have hanti := jointExponentPotential_antitone hX hX_no (by linarith : x₀ ≤ x₀ + 1) (le_refl y₀)
    linarith only [h1, hanti]
  have hu1 : u ≤ 1 := by
    have h1 := hu_line (-1)
    have hext_neg : extU (-1, y₀) = jointExponentPotential X 0 y₀ + 1 := by
      dsimp [extU]
      rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_eq_left hy₀,
        show max (-(-1 : ℝ)) 0 = 1 by norm_num, max_eq_right (neg_nonpos.mpr hy₀), add_zero]
    rw [hext0, hext_neg] at h1
    have hlip := (abs_le.mp (jointExponentPotential_lipschitz_fst hX hX_no 0 x₀ y₀)).2
    rw [zero_sub, abs_neg, abs_of_nonneg hx₀] at hlip
    have hu_mul : u * (x₀ + 1) ≤ x₀ + 1 := by linarith only [h1, hlip]
    have hx1_pos : 0 < x₀ + 1 := by linarith only [hx₀]
    nlinarith only [hu_mul, hx1_pos]
  -- Step 2: Marginal infimum `g₁(y) = inf_{x : ℝ} (extU(x, y) + u * x)` is bounded below and convex!
  have hmarg_nn : ∀ x y : ℝ, 0 ≤ extU (x, y) + u * x := by
    intro x y
    have hU0 := (jointExponentPotential_le_finite hX hX_no (le_refl 1) (max x 0) (max y 0)).1
    have hy_nn : 0 ≤ max (-y) 0 := le_max_right _ _
    dsimp [extU]
    rcases le_total 0 x with hx | hx
    · have hux : 0 ≤ u * x := mul_nonneg hu0 hx
      have hx_nn : 0 ≤ max (-x) 0 := le_max_right _ _
      linarith only [hU0, hx_nn, hy_nn, hux]
    · rw [max_eq_left (neg_nonneg.mpr hx)]
      have h1 : 0 ≤ (1 - u) * (-x) := mul_nonneg (sub_nonneg.mpr hu1) (neg_nonneg.mpr hx)
      linarith only [hU0, hy_nn, h1]
  let g₁ : ℝ → ℝ := fun y => sInf { val : ℝ | ∃ x : ℝ, val = extU (x, y) + u * x }
  have hg₁_bdd : ∀ y : ℝ, BddBelow { val : ℝ | ∃ x : ℝ, val = extU (x, y) + u * x } := by
    intro y; refine ⟨0, ?_⟩; rintro val ⟨x, rfl⟩; exact hmarg_nn x y
  have hg₁_le : ∀ x y : ℝ, g₁ y ≤ extU (x, y) + u * x := fun x y =>
    csInf_le (hg₁_bdd y) ⟨x, rfl⟩
  have hg₁_y₀ : g₁ y₀ = extU (x₀, y₀) + u * x₀ := by
    apply le_antisymm (hg₁_le x₀ y₀)
    refine le_csInf ⟨_, x₀, rfl⟩ ?_
    rintro val ⟨x, rfl⟩
    exact hu_line x
  have hg₁_conv : ∀ y₁ y₂ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
      g₁ (θ₁ * y₁ + θ₂ * y₂) ≤ θ₁ * g₁ y₁ + θ₂ * g₁ y₂ := by
    intro y₁ y₂ θ₁ θ₂ hθ₁ hθ₂ hθ_sum
    by_cases h1 : θ₁ = 0
    · subst h1; have h2 : θ₂ = 1 := by linarith only [hθ_sum]
      subst h2; simp
    · by_cases h2 : θ₂ = 0
      · subst h2; have h1' : θ₁ = 1 := by linarith only [hθ_sum]
        subst h1'; simp
      · have hθ₁_pos : 0 < θ₁ := lt_of_le_of_ne hθ₁ (Ne.symm h1)
        have hθ₂_pos : 0 < θ₂ := lt_of_le_of_ne hθ₂ (Ne.symm h2)
        by_contra hnot
        let ε : ℝ := g₁ (θ₁ * y₁ + θ₂ * y₂) - (θ₁ * g₁ y₁ + θ₂ * g₁ y₂)
        have hε_pos : 0 < ε := sub_pos.mpr (not_le.mp hnot)
        have hex₁ : ∃ x₁ : ℝ, extU (x₁, y₁) + u * x₁ < g₁ y₁ + ε / 2 := by
          by_contra hall
          have hge : g₁ y₁ + ε / 2 ≤ g₁ y₁ := by
            refine le_csInf ⟨_, 0, rfl⟩ ?_
            rintro val ⟨x₁, rfl⟩
            by_contra hlt; exact hall ⟨x₁, not_le.mp hlt⟩
          linarith only [hge, hε_pos]
        have hex₂ : ∃ x₂ : ℝ, extU (x₂, y₂) + u * x₂ < g₁ y₂ + ε / 2 := by
          by_contra hall
          have hge : g₁ y₂ + ε / 2 ≤ g₁ y₂ := by
            refine le_csInf ⟨_, 0, rfl⟩ ?_
            rintro val ⟨x₂, rfl⟩
            by_contra hlt; exact hall ⟨x₂, not_le.mp hlt⟩
          linarith only [hge, hε_pos]
        rcases hex₁ with ⟨x₁, hx₁⟩
        rcases hex₂ with ⟨x₂, hx₂⟩
        have hle_θ := hg₁_le (θ₁ * x₁ + θ₂ * x₂) (θ₁ * y₁ + θ₂ * y₂)
        have hc := hextU_conv (x₁, y₁) (x₂, y₂) θ₁ θ₂ hθ₁ hθ₂ hθ_sum
        have hm1 := mul_lt_mul_of_pos_left hx₁ hθ₁_pos
        have hm2 := mul_lt_mul_of_pos_left hx₂ hθ₂_pos
        have halg : θ₁ * (extU (x₁, y₁) + u * x₁) + θ₂ * (extU (x₂, y₂) + u * x₂) =
            (θ₁ * extU (x₁, y₁) + θ₂ * extU (x₂, y₂)) + u * (θ₁ * x₁ + θ₂ * x₂) := by ring
        have halg2 : θ₁ * (g₁ y₁ + ε / 2) + θ₂ * (g₁ y₂ + ε / 2) =
            (θ₁ * g₁ y₁ + θ₂ * g₁ y₂) + (θ₁ + θ₂) * (ε / 2) := by ring
        rw [hθ_sum, one_mul] at halg2
        dsimp [ε] at hε_pos
        linarith only [hle_θ, hc, hm1, hm2, halg, halg2, hε_pos]
  have hg₁_step : ∀ k : ℝ, 0 < k → -k ≤ g₁ (y₀ + k) - g₁ y₀ := by
    intro k hk
    have hge : g₁ y₀ - k ≤ g₁ (y₀ + k) := by
      refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro val ⟨x, rfl⟩
      have hstep := hextU_step_y x y₀ k hk
      have hle := hg₁_le x y₀
      linarith only [hstep, hle]
    linarith only [hge]
  -- Step 3: 1D subgradient `v` of `g₁` at `y₀` yields joint 2D subgradient `(u, v)`!
  rcases exists_subderiv_1d hg₁_conv hg₁_step with ⟨v, hv_line⟩
  have hsubgrad : ∀ x y : ℝ,
      u * x₀ + v * y₀ + extU (x₀, y₀) ≤ u * x + v * y + extU (x, y) := by
    intro x y
    have h1 := hv_line y
    rw [hg₁_y₀] at h1
    have h2 := hg₁_le x y
    linarith only [h1, h2]
  -- Deduce `0 ≤ v ≤ 1`!
  have hv0 : 0 ≤ v := by
    have h1 := hsubgrad x₀ (y₀ + 1)
    rw [hext0, hextU_nonneg_quad hx₀ (by linarith only [hy₀])] at h1
    have hanti := jointExponentPotential_antitone hX hX_no (le_refl x₀) (by linarith : y₀ ≤ y₀ + 1)
    linarith only [h1, hanti]
  have hv1 : v ≤ 1 := by
    have h1 := hsubgrad x₀ (-1)
    have hext_neg : extU (x₀, -1) = jointExponentPotential X x₀ 0 + 1 := by
      dsimp [extU]
      rw [max_eq_left hx₀, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
        max_eq_right (neg_nonpos.mpr hx₀), show max (-(-1 : ℝ)) 0 = 1 by norm_num]
      ring
    rw [hext0, hext_neg] at h1
    have hlip := (abs_le.mp (jointExponentPotential_lipschitz_snd hX hX_no x₀ 0 y₀)).2
    rw [zero_sub, abs_neg, abs_of_nonneg hy₀] at hlip
    have hv_mul : v * (y₀ + 1) ≤ y₀ + 1 := by linarith only [h1, hlip]
    have hy1_pos : 0 < y₀ + 1 := by linarith only [hy₀]
    nlinarith only [hv_mul, hy1_pos]
  -- Evaluate `g_X(u, v) ≥ U_X(x₀, y₀) + u x₀ + v y₀`!
  have hg_ge : jointExponentPotential X x₀ y₀ + u * x₀ + v * y₀ ≤ spectralLogMoment X u v := by
    rw [spectralLogMoment_eq_legendre_inf hX hX_no hu0 hu1 hv0 hv1]
    refine le_csInf ⟨_, 0, le_refl 0, 0, le_refl 0, rfl⟩ ?_
    rintro val ⟨x, hx, y, hy, rfl⟩
    have hs := hsubgrad x y
    rw [hext0, hextU_nonneg_quad hx hy] at hs
    linarith only [hs]
  have hg_le := spectralLogMoment_le_add_linear hX hX_no hu0 hu1 hv0 hv1 hx₀ hy₀
  have hattain : jointExponentPotential X x₀ y₀ = spectralLogMoment X u v - u * x₀ - v * y₀ := by
    linarith only [hg_ge, hg_le]
  refine ⟨⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, hattain⟩, ?_⟩
  apply le_antisymm
  · have hbdd : BddAbove { val : ℝ | ∃ u' ∈ Set.Icc (0 : ℝ) 1, ∃ v' ∈ Set.Icc (0 : ℝ) 1,
        val = spectralLogMoment X u' v' - u' * x₀ - v' * y₀ } := by
      refine ⟨jointExponentPotential X x₀ y₀, ?_⟩
      rintro val ⟨u', ⟨hu'0, hu'1⟩, v', ⟨hv'0, hv'1⟩, rfl⟩
      have hle := spectralLogMoment_le_add_linear hX hX_no hu'0 hu'1 hv'0 hv'1 hx₀ hy₀
      linarith only [hle]
    rw [hattain]
    exact le_csSup hbdd ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩
  · refine csSup_le ⟨_, u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩ ?_
    rintro val ⟨u', ⟨hu'0, hu'1⟩, v', ⟨hv'0, hv'1⟩, rfl⟩
    have hle := spectralLogMoment_le_add_linear hX hX_no hu'0 hu'1 hv'0 hv'1 hx₀ hy₀
    linarith only [hle]

/-- First Legendre–Fenchel duality identity on `[0, ∞)²`. -/
theorem jointExponentPotential_eq_legendre_sup {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) :
    jointExponentPotential X x₀ y₀ =
      sSup { val : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        val = spectralLogMoment X u v - u * x₀ - v * y₀ } :=
  (jointExponentPotential_eq_legendre_sup_and_attained hX hX_no hx₀ hy₀).2

/-! ### 4B. Boundary & Global Lower Bound Identities and Common `CPTPMap` Data Processing -/

/-- Exact origin evaluation `U_{X, n}(0, 0) = -2 log F(X_0, X_1)` for every finite `n ≥ 1`. -/
theorem finiteJointExponentPotential_zero_zero {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (_hX_no : IsPairwiseNonOrthogonal X)
    {n : ℕ} (hn : 1 ≤ n) :
    finiteJointExponentPotential X n 0 0 = -2 * Real.log (rootFidelity (X 0) (X 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let An := matTensorPow (X 0) n
  let Bn := matTensorPow (X 1) n
  have hAn := isDensityMatrix_matTensorPow (hX 0) n
  have hBn := isDensityMatrix_matTensorPow (hX 1) n
  have hmax_eq : blockMaxRootFidelity n An Bn 0 0 = (rootFidelity (X 0) (X 1)) ^ n := by
    rw [← rootFidelity_matTensorPow (hX 0).1 (hX 1).1 n]
    apply le_antisymm
    · refine blockMaxRootFidelity_le_of_forall hAn.1 hBn.1 fun P Q hfeas => ?_
      have hp_le : P ≼ₗ An := by
        have h := hfeas.2.2.1
        simpa using h
      have hq_le : Q ≼ₗ Bn := by
        have h := hfeas.2.2.2.1
        simpa using h
      exact rootFidelity_mono_loewner hfeas.1 hAn.1 hfeas.2.1 hBn.1 hp_le hq_le
    · refine le_blockMaxRootFidelity ⟨hAn.1, hBn.1, ?_, ?_, ?_, ?_⟩
      · simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
        exact LoewnerLE.refl An
      · simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
        exact LoewnerLE.refl Bn
      · rw [hAn.2, Complex.one_re]
      · rw [hBn.2, Complex.one_re]
  unfold finiteJointExponentPotential blockJointExponentPotential
  dsimp [An, Bn] at hmax_eq
  rw [hmax_eq, Real.log_pow]
  field_simp [hn_ne]

/-- Boundary identity `U_X(0, 0) = -2 log F(X_0, X_1)`. -/
theorem jointExponentPotential_zero_zero {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X) :
    jointExponentPotential X 0 0 = -2 * Real.log (rootFidelity (X 0) (X 1)) := by
  unfold jointExponentPotential
  apply le_antisymm
  · have hb : BddBelow { val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = finiteJointExponentPotential X n 0 0 } := by
      refine ⟨0, ?_⟩
      rintro val ⟨n, hn, rfl⟩
      exact finiteJointExponentPotential_nonneg hX hX_no hn 0 0
    have h1 := csInf_le hb ⟨1, le_refl 1, rfl⟩
    rwa [finiteJointExponentPotential_zero_zero hX hX_no (le_refl 1)] at h1
  · refine le_csInf ⟨finiteJointExponentPotential X 1 0 0, 1, le_refl 1, rfl⟩ ?_
    rintro val ⟨n, hn, rfl⟩
    rw [finiteJointExponentPotential_zero_zero hX hX_no hn]

/-- Boundary identity `g_X(1, 1) = -2 log F(X_0, X_1)`. -/
theorem spectralLogMoment_one_one {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) :
    spectralLogMoment X 1 1 = -2 * Real.log (rootFidelity (X 0) (X 1)) := by
  unfold spectralLogMoment pairLogMoment
  have hnot : ¬ ((1 : ℝ) + 1 ≤ 0) := by norm_num
  simp only [hnot, ↓reduceIte]
  have hdiv : (2 : ℝ) / (1 + 1) = 1 := by norm_num
  rw [hdiv]
  unfold schattenNorm
  rw [div_one, Real.rpow_one]
  change -2 * Real.log (schattenNormPow (psdSqrt (X 0) * psdSqrt (X 1)) 1) = _
  rw [← rootFidelity_eq_schattenNorm_one (hX 0).1 (hX 1).1]

/-- Combined boundary identity `U_X(0, 0) = g_X(1, 1) = -2 log F(X_0, X_1)`. -/
theorem jointExponentPotential_zero_zero_eq_spectralLogMoment_one_one
    {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X) :
    jointExponentPotential X 0 0 = spectralLogMoment X 1 1 ∧
    spectralLogMoment X 1 1 = -2 * Real.log (rootFidelity (X 0) (X 1)) := by
  rw [jointExponentPotential_zero_zero hX hX_no, spectralLogMoment_one_one hX]
  exact ⟨rfl, rfl⟩

/-- Origin log-moment identity `g_X(0, 0) = -2 log ‖Π_{X_0} Π_{X_1}‖_op`. -/
theorem spectralLogMoment_zero_zero {d : ℕ} (X : Experiment 2 d) :
    spectralLogMoment X 0 0 = -2 * Real.log (opNorm (supportProj (X 0) * supportProj (X 1))) := by
  unfold spectralLogMoment pairLogMoment
  simp

/-- Global lower bound `U_X(x, y) ≥ g_X(0, 0) = -2 log ‖Π_{X_0} Π_{X_1}‖_op` for all `x, y ≥ 0`. -/
theorem jointExponentPotential_ge_spectralLogMoment_zero_zero
    {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    spectralLogMoment X 0 0 ≤ jointExponentPotential X x y := by
  have h := spectralLogMoment_le_add_linear hX hX_no
    (le_refl (0 : ℝ)) zero_le_one (le_refl (0 : ℝ)) zero_le_one hx hy
  simpa using h

/-- Common `CPTPMap` data-processing inequality for the asymptotic joint-exponent potential `U_X`:
    if `Φ(X) = Y`, then `U_Y(x, y) ≤ U_X(x, y)` for all `x, y : ℝ`. -/
theorem jointExponentPotential_le_of_cptp {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (hY : IsValidExperiment Y) (hY_no : IsPairwiseNonOrthogonal Y)
    (Φ : CPTPMap d₁ d₂) (hΦ : ∀ i : Fin 2, Φ.apply (X i) = Y i)
    (x y : ℝ) :
    jointExponentPotential Y x y ≤ jointExponentPotential X x y := by
  refine le_csInf ⟨finiteJointExponentPotential X 1 x y, 1, le_refl 1, rfl⟩ ?_
  rintro val ⟨n, hn, rfl⟩
  refine le_trans (jointExponentPotential_le_finite hY hY_no hn x y).2 ?_
  unfold finiteJointExponentPotential blockJointExponentPotential
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hfid_le :
      blockMaxRootFidelity n (matTensorPow (X 0) n) (matTensorPow (X 1) n) x y ≤
        blockMaxRootFidelity n (matTensorPow (Y 0) n) (matTensorPow (Y 1) n) x y := by
    have h := blockMaxRootFidelity_le_of_cptp (Φ.tensorPow n) n
      (isPSD_matTensorPow (hX 0).1 n) (isPSD_matTensorPow (hX 1).1 n) x y
    rwa [Φ.tensorPow_apply (X 0) n, Φ.tensorPow_apply (X 1) n, hΦ 0, hΦ 1] at h
  have hposX := blockMaxRootFidelity_pos n
    (isDensityMatrix_matTensorPow (hX 0) n) (isDensityMatrix_matTensorPow (hX 1) n)
    (trace_mul_matTensorPow_pos (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n) x y
  have hlog := Real.log_le_log hposX hfid_le
  have h2n : 0 ≤ 2 / (n : ℝ) := div_nonneg (by norm_num) (le_of_lt hn_pos)
  nlinarith only [hlog, h2n]

/-- Common `CPTPMap` data-processing inequality for the two-parameter spectral log-moment `g_X`:
    if `Φ(X) = Y`, then `g_Y(u, v) ≤ g_X(u, v)` for all `0 ≤ u, v ≤ 1`. -/
theorem spectralLogMoment_le_of_cptp {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (hY : IsValidExperiment Y) (hY_no : IsPairwiseNonOrthogonal Y)
    (Φ : CPTPMap d₁ d₂) (hΦ : ∀ i : Fin 2, Φ.apply (X i) = Y i)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    spectralLogMoment Y u v ≤ spectralLogMoment X u v := by
  rw [spectralLogMoment_eq_legendre_inf hX hX_no hu0 hu1 hv0 hv1]
  refine le_csInf ⟨_, 0, le_refl 0, 0, le_refl 0, rfl⟩ ?_
  rintro val ⟨x, hx, y, hy, rfl⟩
  have hUY_le := jointExponentPotential_le_of_cptp hX hX_no hY hY_no Φ hΦ x y
  have hgY_le := spectralLogMoment_le_add_linear hY hY_no hu0 hu1 hv0 hv1 hx hy
  linarith only [hUY_le, hgY_le]

end ZeroInterDuality


