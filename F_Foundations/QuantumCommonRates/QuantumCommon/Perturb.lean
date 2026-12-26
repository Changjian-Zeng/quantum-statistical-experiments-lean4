import QuantumCommon.FlagRepair
import QuantumCommon.Section

/-! Physical degradation and domination for the one-sided repair theorem. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Random replacement by the second state perturbs only the first row. -/
theorem perturb_exact (B A : Matrix ι ι ℂ) (e : ℝ)
    (hb : IsQuantumState B) (ha : IsQuantumState A) (he : 0 ≤ e) (he' : e ≤ 1) :
    Exact ![B,A] ![repairPerturb B A e,A] := by
  obtain ⟨Φ,hΦ⟩ := replacement_channel A ha
  refine ⟨CPTPMap.convexComb (CPTPMap.id ι) Φ e he he', ?_⟩
  intro i
  rw [CPTPMap.convexComb_apply, CPTPMap.id_apply, hΦ]
  fin_cases i
  · simp [hb.2, repairPerturb]
  · change ((1 - e : ℝ) : ℂ) • A + (e : ℂ) • (A.trace • A) = A
    rw [ha.2, one_smul, ← add_smul, Complex.ofReal_sub, sub_add_cancel, Complex.ofReal_one, one_smul]

/-- A trace bound on the pullback along a section of the square root
suffices on the support; no inverse on the ambient space is required. -/
theorem dom_of_range (B A : Matrix ι ι ℂ)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ c : ℝ, 1 < c ∧ LoewnerLE A ((c : ℂ) • B) := by
  let S := CFC.sqrt B
  have hS : S * Sᴴ = B := by
    have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    rw [hp.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self B hb.1.nonneg
  obtain ⟨K,hK,_⟩ := orthogonalSection S
  have hB : S * K * B = B := by rw [← hS, ← Matrix.mul_assoc, hK]
  have hA : S * K * A = A := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := h (show A.mulVecLin x ∈ LinearMap.range A.mulVecLin from ⟨x,rfl⟩)
    change B *ᵥ y = A *ᵥ x at hy
    change (S * K * A) *ᵥ x = A *ᵥ x
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hB]
  have hA' : A * (S * K)ᴴ = A := by
    simpa only [conjTranspose_mul, ha.1.isHermitian.eq] using congrArg Matrix.conjTranspose hA
  let T := K * A * Kᴴ
  have hp : T.PosSemidef := ha.1.mul_mul_conjTranspose_same K
  have hT : S * T * Sᴴ = A := by
    dsimp [T]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← conjTranspose_mul, hA']
  have hl := loewnerLE_conjTranspose_mul_mul (psd_le_trace_re_smul_one hp) S
  rw [hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS] at hl
  have ht := posSemidef_trace_re_nonneg hp
  refine ⟨T.trace.re + 2, by linarith, loewnerLE_trans hl ?_⟩
  rw [LoewnerLE, Complex.ofReal_add, add_smul, add_sub_cancel_left]
  exact hb.1.smul (by norm_num)

end QuantumCommon
