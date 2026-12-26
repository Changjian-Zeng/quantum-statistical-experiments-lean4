import QuantumCommon.WinProj

/-! A direct block solution for the product with a diagonal density.
    Both factors may have zero eigenvalues. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker

set_option maxHeartbeats 900000

variable {U D : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
  {A : Sq U} {d : D → ℝ}

omit [Fintype U] in
theorem winNorm_res_pos (ha : A.PosSemidef) {v : ℝ} (hv : 0 ≤ v) :
    (1 + (v:ℂ) • A).PosDef :=
  PosDef.one.add_posSemidef (ha.smul (show (0:ℂ) ≤ v by exact_mod_cast hv))

def winNormBlocks (T : D → Matrix U Unit ℂ) (e : D → ℂ) : Matrix (U × D) Unit ℂ :=
  Matrix.of fun p i => T p.2 p.1 i * e p.2

omit [DecidableEq U] in
theorem winNormBlocks_mul (d : D → ℝ) (e : D → ℂ) (A : Sq U)
    (T : D → Matrix U Unit ℂ) (i : U) (j : D) (k : Unit) :
    ((A ⊗ₖ realDiag d) * winNormBlocks T e) (i,j) k =
    (d j : ℂ) * (A * T j) i k * e j := by
  simp [Matrix.mul_apply, kroneckerMap_apply, realDiag, diagonal_apply, winNormBlocks,
    Fintype.sum_prod_type, mul_ite, ite_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem winNormBlocks_inv (ha : A.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (J : Matrix U Unit ℂ) (e : D → ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (1 + (v:ℂ) • (A ⊗ₖ realDiag d))⁻¹ * winLift J e =
    winNormBlocks (fun j => (1 + ((v*d j:ℝ):ℂ) • A)⁻¹ * J) e := by
  let T (j : D) := (1 + ((v*d j:ℝ):ℂ) • A)⁻¹ * J
  let M := 1 + (v:ℂ) • (A ⊗ₖ realDiag d)
  have hp : (realDiag d).PosSemidef :=
    PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hd i, rfl⟩)
  have hm : M.PosDef := winNorm_res_pos (ha.kronecker hp) hv
  have ht (j : D) : T j + ((v*d j:ℝ):ℂ) • (A*T j) = J := by
    have h := winNorm_res_pos ha (mul_nonneg hv (hd j))
    calc
      _ = (1 + ((v*d j:ℝ):ℂ) • A) * T j := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = J := by
        unfold T
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
          (Matrix.isUnit_iff_isUnit_det _ |>.mp h.isUnit), Matrix.one_mul]
  have hsol : M * winNormBlocks T e = winLift J e := by
    unfold M
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    ext ⟨i,j⟩ k
    rw [Matrix.add_apply, Matrix.smul_apply, winNormBlocks_mul]
    change T j i k * e j + (v:ℂ) * ((d j : ℂ) * (A*T j) i k * e j) = J i k * e j
    have hj := congrArg (fun P : Matrix U Unit ℂ => P i k) (ht j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul] at hj
    rw [← hj]
    ring
  rw [← hsol, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (M.isUnit_iff_isUnit_det.mp hm.isUnit), Matrix.one_mul]

omit [DecidableEq U] [DecidableEq D] in
theorem winNormBlocks_read (T : D → Matrix U Unit ℂ) (J : Matrix U Unit ℂ)
    (e : D → ℂ) :
    ((winLift J e)ᴴ * winNormBlocks T e) () () =
      ∑ j, star (e j) * e j * ((Jᴴ * T j) () ()) := by
  simp only [Matrix.mul_apply, winLift, winNormBlocks, Matrix.of_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem winRead_lift (ha : A.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (J : Matrix U Unit ℂ) (e : D → ℂ) {v : ℝ} (hv : 0 ≤ v) :
    winRead (A ⊗ₖ realDiag d) (winLift J e) v =
    ∑ j, (star (e j)*e j).re * winRead A J (v*d j) := by
  have hi (j : D) : (star (e j) * e j).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [winRead, Matrix.mul_assoc, winNormBlocks_inv ha hd J e hv, winNormBlocks_read,
    Complex.re_sum, Complex.mul_re, hi, zero_mul, sub_zero]

end QuantumCommon
