import QuantumCommon.WinProj

/-! Realization of a finite positive table on its own index space. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker

variable {D : Type} [Fintype D] {a w : D → ℝ}

def winNormD (a : D → ℝ) (i : D) := a i / ∑ j, a j
def winNormE (w : D → ℝ) (i : D) : ℂ := Real.sqrt (winNormD w i)
def winNormAux [DecidableEq D] (a w : D → ℝ) : Fin 2 → Sq D :=
  ![realDiag (winNormD a), vecProj (winNormE w)]

variable [Nonempty D]

theorem winNorm_sum_pos (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i :=
  Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty

theorem winNormD_pos (ha : ∀ i, 0 < a i) (i : D) : 0 < winNormD a i :=
  div_pos (ha i) (winNorm_sum_pos ha)

theorem winNormD_sum (ha : ∀ i, 0 < a i) : ∑ i, winNormD a i = 1 := by
  simp only [winNormD, ← Finset.sum_div, div_self (winNorm_sum_pos ha).ne']

theorem winNormE_weight (hw : ∀ i, 0 < w i) (i : D) :
    star (winNormE w i) * winNormE w i = (winNormD w i : ℂ) := by
  unfold winNormE
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (winNormD_pos hw i).le]

theorem winNormE_unit (hw : ∀ i, 0 < w i) :
    star (winNormE w) ⬝ᵥ winNormE w = 1 := by
  simp only [dotProduct, Pi.star_apply, winNormE_weight hw,
    ← Complex.ofReal_sum, winNormD_sum hw, Complex.ofReal_one]

section States
variable [DecidableEq D]

theorem winNormAux_states (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    ∀ i, IsQuantumState (winNormAux a w i) :=
  binActivation_states (winNormD_pos ha) (winNormD_sum ha) (winNormE_unit hw)

theorem winNormAux_posDef (ha : ∀ i, 0 < a i) (w : D → ℝ) :
    (winNormAux a w 0).PosDef :=
  realDiag_pos (winNormD_pos ha)

theorem winNormAux_pure (a : D → ℝ) (hw : ∀ i, 0 < w i) :
    winNormAux a w 1 * winNormAux a w 1 = winNormAux a w 1 := by
  change vecProj (winNormE w) * vecProj (winNormE w) = vecProj (winNormE w)
  unfold vecProj
  rw [vecMulVec_mul_vecMulVec, winNormE_unit hw, one_smul]

theorem winNormAux_rank (ha : ∀ i, 0 < a i) (w : D → ℝ) :
    (winNormAux a w 0).rank = Fintype.card D :=
  Matrix.rank_of_isUnit _ (winNormAux_posDef ha w).isUnit

theorem winNormAux_overlap (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    0 < (winNormAux a w 0 * winNormAux a w 1).trace.re := by
  have he (i : D) : vecProj (winNormE w) i i = (winNormD w i : ℂ) :=
    (mul_comm _ _).trans (winNormE_weight hw i)
  change 0 < (realDiag (winNormD a) * vecProj (winNormE w)).trace.re
  simp only [Matrix.trace, diag_apply, realDiag, diagonal_mul, he,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => mul_pos (winNormD_pos ha i) (winNormD_pos hw i))
    Finset.univ_nonempty

theorem winNormAux_nonorth (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    winNormAux a w 0 * winNormAux a w 1 ≠ 0 := by
  intro h
  have he := winNormAux_overlap ha hw
  simp [h] at he

end States

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {A : Sq U} {B : Sq V} {J : Matrix U Unit ℂ} {L : Matrix V Unit ℂ}

omit [Nonempty D] in
theorem winTbl.rescale (h : winTbl A J B L a w)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    winTbl A J B L (fun i => a i / s) (fun i => w i / t) := by
  refine ⟨fun i => div_pos (h.pos i) hs, fun i => div_pos (h.weight i) ht, ?_⟩
  intro v hv
  have e := div_le_div_of_nonneg_right (h.test (v/s) (div_pos hv hs)) ht.le
  simpa only [Finset.sum_div, div_mul_eq_mul_div, mul_div_assoc] using e

theorem winTbl_norm_iff (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) :
    winTbl A J B L a w ↔ winTbl A J B L (winNormD a) (winNormD w) := by
  have hs := winNorm_sum_pos ha
  have ht := winNorm_sum_pos hw
  refine ⟨fun h => h.rescale hs ht, fun h => ?_⟩
  have h' := h.rescale (inv_pos.mpr hs) (inv_pos.mpr ht)
  simpa only [winNormD, div_inv_eq_mul, div_mul_cancel₀ _ hs.ne',
    div_mul_cancel₀ _ ht.ne'] using h'

end QuantumCommon
