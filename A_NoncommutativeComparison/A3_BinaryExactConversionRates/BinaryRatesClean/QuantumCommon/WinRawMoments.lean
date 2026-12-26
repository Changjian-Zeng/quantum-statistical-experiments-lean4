import QuantumCommon.WinRawExample
import QuantumCommon.WinFaceSwapBasis

/-! All the moment tests on the original faces of the raw example.
    The chosen channel is the same for every exponent. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {n : ℕ}

theorem winRawMoments_diag {x : I → ℝ} (hx : ∀ i, 0 < x i) (p : ℝ) :
    mpow (realDiag x) p = realDiag (fun i => (x i)^p) := by
  have h := (realDiag_pos hx).1
  let U : Sq I := h.eigenvectorUnitary
  have h₁ : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have h₂ : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : realDiag x * U = U * realDiag h.eigenvalues := by
    calc
      _ = (U * realDiag h.eigenvalues * Uᴴ) * U := congrArg (fun M => M * U) (spec_eq h)
      _ = _ := by rw [Matrix.mul_assoc,h₁,Matrix.mul_one]
  have hf := frame_diag_map U x h.eigenvalues (fun a => a^p) he
  rw [mpow_eq h]
  change U * realDiag (fun i => h.eigenvalues i ^ p) * Uᴴ = _
  rw [← hf, Matrix.mul_assoc, h₂, Matrix.mul_one]

theorem winRawMoments_law {x : I → ℝ} (hx : ∀ i, 0 < x i) (p : ℝ) (n : ℕ) :
    mpow (tensorPowerMat (realDiag x) n) p =
      realDiag (fun w => (law x n w)^p) := by
  have h : tensorPowerMat (realDiag x) n = realDiag (law x n) := law_diag x n
  rw [h]
  exact winRawMoments_diag (fun w => Finset.prod_pos fun i _ => hx (w i)) p

theorem winRawMoments_source_word (w : Fin n → Fin 2) (h : law (winRawXlaw 1) n w ≠ 0) :
    law (winRawXlaw 0) n w = (1/32:ℝ)^n := by
  have he (i : Fin n) : winRawXlaw 0 (w i) = 1/32 := by
    have hn : winRawXlaw 1 (w i) ≠ 0 :=
      fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    generalize w i = j at hn ⊢
    fin_cases j
    · norm_num [winRawXlaw]
    · norm_num [winRawXlaw] at hn
  simp [law,he]

theorem winRawMoments_source (n : ℕ) (p : ℝ) :
    mpow (tensorPowerMat (winRawX 0) n) p * tensorPowerMat (winRawX 1) n =
      (((1/32:ℝ)^n)^p) • tensorPowerMat (winRawX 1) n := by
  have hx : ∀ i, 0 < winRawXlaw 0 i := by intro i; fin_cases i <;> norm_num [winRawXlaw]
  have he : tensorPowerMat (winRawX 1) n = realDiag (law (winRawXlaw 1) n) :=
    law_diag (winRawXlaw 1) n
  rw [he, winRawX, winRawMoments_law hx]
  unfold realDiag
  rw [diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext w
  simp only [Pi.smul_apply, Complex.real_smul]
  by_cases hw : law (winRawXlaw 1) n w = 0
  · simp [hw]
  · rw [winRawMoments_source_word w hw]

theorem winRawMoments_source_face (u : WinRawInput n) (p : ℝ) :
    u.columnᴴ * mpow (tensorPowerMat (winRawX 0) n) p * u.column =
      (((1/32:ℝ)^n)^p) • (1 : Sq u.W) := by
  have he : u.column * u.core = tensorPowerMat (winRawX 1) n * u.column := by
    have h := congrArg (fun Y => Y * u.J) (winFaceSwap_fix u)
    simpa only [WinFace.column,WinFace.core,conjTranspose_mul,Matrix.mul_assoc] using h
  let M := mpow (tensorPowerMat (winRawX 0) n) p
  let c := ((1/32:ℝ)^n)^p
  have hfix : (M * u.column) * u.core = (c • u.column) * u.core := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc M, Matrix.smul_mul, he]
    unfold M c
    rw [winRawMoments_source, Matrix.smul_mul]
  have hcol : M * u.column = c • u.column := by
    have h := congrArg (fun Z => Z * u.core⁻¹) hfix
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv u.core
      (u.core.isUnit_iff_isUnit_det.mp u.corePos.isUnit), Matrix.mul_one] using h
  change u.columnᴴ * M * u.column = c • (1 : Sq u.W)
  rw [Matrix.mul_assoc, hcol, Matrix.mul_smul, winFaceSwap_gram]

theorem winRawMoments_target_word (w : Fin n → Fin 2) :
    (1/4:ℝ)^n ≤ law (winRawYlaw 0) n w := by
  have h (i : Fin 2) : (1/4:ℝ) ≤ winRawYlaw 0 i := by
    fin_cases i <;> norm_num [winRawYlaw]
  calc
    _ = ∏ _ : Fin n, (1/4:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => h (w i))

theorem winRawMoments_scalar {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (s : ℝ) :
    0 ≤ s⁻¹ * (x^(-s) - y^(-s)) := by
  rcases le_total 0 s with hs | hs
  · exact mul_nonneg (inv_nonneg.mpr hs)
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.mpr hs)))
  · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs)
      (sub_nonpos.mpr (Real.rpow_le_rpow hx.le h (neg_nonneg.mpr hs)))

theorem winRawMoments_target (n : ℕ) (s : ℝ) :
    (s⁻¹ • (((1/32:ℝ)^n)^(-s) • (1 : Sq (Fin n → Fin 2)) -
      mpow (tensorPowerMat (winRawY 0) n) (-s))).PosSemidef := by
  have hy : ∀ i, 0 < winRawYlaw 0 i := by intro i; fin_cases i <;> norm_num [winRawYlaw]
  rw [winRawY, winRawMoments_law hy]
  let x := (1/32:ℝ)^n
  let d := law (winRawYlaw 0) n
  have hd : ∀ w, 0 ≤ s⁻¹ * (x^(-s) - (d w)^(-s)) := by
    intro w
    exact winRawMoments_scalar (by positivity)
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num : (1/32:ℝ) ≤ 1/4) n).trans
        (winRawMoments_target_word w)) s
  have he : s⁻¹ • (x^(-s) • (1 : Sq (Fin n → Fin 2)) - realDiag (fun w => (d w)^(-s))) =
      realDiag (fun w => s⁻¹ * (x^(-s) - (d w)^(-s))) := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [realDiag, Complex.real_smul]
    · simp [realDiag, Matrix.one_apply_ne h, h]
  rw [he]
  exact mean_block_diag_psd hd

theorem winRawMoments_dual (Ψ : CPTPMap I G) {a r : ℝ} {M : Sq G}
    (h : (r • (a • (1 : Sq G) - M)).PosSemidef) :
    (r • (a • (1 : Sq I) - meanDualApply Ψ M)).PosSemidef := by
  have he := Matrix.posSemidef_sum Finset.univ
    (fun i _ => h.conjTranspose_mul_mul_same (Ψ.kraus i))
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, ← Finset.smul_sum, Finset.sum_sub_distrib, Ψ.trace_preserving] at he
  exact he

theorem winRaw_meets (u : WinRawInput n) (v : WinRawOutput n)
    (Ψ : CPTPMap u.W v.W) (h : Ψ.apply u.core = v.core) : WinMeets u v Ψ 1 := by
  refine ⟨h,le_rfl,?_⟩
  intro s _ _ _
  rw [Real.one_rpow, one_smul, winRawMoments_source_face u]
  apply winRawMoments_dual
  have he := (winRawMoments_target n s).conjTranspose_mul_mul_same v.column
  rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, winFaceSwap_gram] at he

theorem winRaw_joint (n : ℕ) :
    plainBlocks winRawX winRawY n n ∧
    (∃ (u : WinRawInput n) (v : WinRawOutput n) (Ψ : CPTPMap u.W v.W),
      WinMeets u v Ψ 1 ∧ winKrausCount Ψ = 2^n) ∧
    ∀ (u : WinRawInput n) (v : WinRawOutput n) (Ψ : CPTPMap u.W v.W),
      Ψ.apply u.core = v.core → WinMeets u v Ψ 1 ∧ winKrausCount Ψ = 2^n := by
  obtain ⟨u,v,Ψ,he,hk⟩ := winRaw_attained n
  exact ⟨winRaw_equal n, ⟨u,v,Ψ,winRaw_meets u v Ψ he,hk⟩,
    fun a b T h => ⟨winRaw_meets a b T h,winRaw_rank a b T h⟩⟩

end QuantumCommon
