import QuantumCommon.BinSlopeMass

/-! Exact rank-one domination for the finite auxiliary pair. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Finset
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem binStart_rankOne {I : Type} [Fintype I] {C : Matrix I I ℂ}
    {u w : I → ℂ} {d : ℝ} (hc : C.PosSemidef) (hw : C *ᵥ w = u)
    (hd : 0 < d) (he : star w ⬝ᵥ u = (d:ℂ)) (α : ℝ) :
    (C - (α:ℂ) • vecProj u).PosSemidef ↔ α ≤ 1/d := by
  have hquad (x : I → ℂ) :
      (star x ⬝ᵥ ((C - (α:ℂ) • vecProj u) *ᵥ x)).re =
        (star x ⬝ᵥ (C *ᵥ x)).re - α * ‖star x ⬝ᵥ u‖^2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_vecProj_mulVec, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  constructor
  · intro h
    have h₁ : 0 ≤ (star w ⬝ᵥ ((C - (α:ℂ) • vecProj u) *ᵥ w)).re := h.re_dotProduct_nonneg w
    rw [hquad,hw,he,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at h₁
    rw [le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ hd
    linarith only [h₁]
  · intro h
    have hm : (C - (α:ℂ) • vecProj u).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul,
        hc.1.eq, (vecProj_isHermitian u).eq, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hm, fun x => Complex.le_def.mpr ⟨?_, (herm_quad_im_zero hm x).symm⟩⟩
    rw [Complex.zero_re,hquad,sub_nonneg]
    have hv := psd_cauchy_schwarz hc w x
    rw [hw,he,Complex.ofReal_re] at hv
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ hd, mul_comm]
    exact hv

theorem binStart_moment (N j : ℕ) :
    binMean N (fun i => 2^i) j = (3/2:ℝ)^N * 2^j := by
  induction N generalizing j with
  | zero => simp [binMean,binWeight]
  | succ N ih =>
    rw [binMean_succ, ih, ih, pow_succ, pow_succ]
    ring

theorem binStart_expectation (N : ℕ) :
    (∑ i : Fin (N+1), binWeight N i.val * (2^i.val * binNorm N)) =
      binNorm N * (3/2)^N := by
  rw [Fin.sum_univ_eq_sum_range (fun i => binWeight N i * (2^i * binNorm N))]
  simp only [← mul_assoc, ← sum_mul]
  have h := binStart_moment N 0
  simp only [binMean, zero_add, pow_zero, mul_one] at h
  rw [h,mul_comm]

def binStartVector (N : ℕ) (i : Fin (N+1)) : ℂ :=
  ((2^i.val * binNorm N : ℝ) : ℂ) * binAnchor N i

theorem binStart_solve (N : ℕ) :
    realDiag (binAux N) *ᵥ binStartVector N = binAnchor N := by
  ext i
  have h : 0 < (2^i.val * binNorm N : ℝ) := mul_pos (by positivity) (binNorm_pos N)
  have hn : ((2^i.val * binNorm N : ℝ):ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [realDiag, mulVec_diagonal, binStartVector, binAux, Complex.ofReal_inv]
  exact inv_mul_cancel_left₀ hn _

theorem binStart_value (N : ℕ) :
    star (binStartVector N) ⬝ᵥ binAnchor N = ((binNorm N * (3/2)^N : ℝ) : ℂ) := by
  rw [← binStart_expectation, Complex.ofReal_sum]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, binStartVector, star_mul, show star ((2^i.val * binNorm N : ℝ):ℂ) =
    ((2^i.val * binNorm N : ℝ):ℂ) by simp, Complex.ofReal_mul (binWeight N i.val), ← binAnchor_weight N i]
  ring

theorem binStart_iff (N : ℕ) (α : ℝ) :
    (realDiag (binAux N) - (α:ℂ) • vecProj (binAnchor N)).PosSemidef ↔
      α ≤ 1 / (binNorm N * (3/2)^N) :=
  binStart_rankOne (binAux_state N).1.posSemidef (binStart_solve N)
    (mul_pos (binNorm_pos N) (by positivity)) (binStart_value N) α

theorem binStart_states (N : ℕ) :
    ∀ i : Fin 2, IsQuantumState (![realDiag (binAux N), vecProj (binAnchor N)] i) := by
  intro i
  fin_cases i
  · exact ⟨(binAux_state N).1.posSemidef, (binAux_state N).2⟩
  · refine ⟨vecProj_posSemidef _, ?_⟩
    change (vecProj (binAnchor N)).trace = 1
    rw [vecProj, trace_vecMulVec, dotProduct_comm, binAnchor_unit]

end QuantumCommon
