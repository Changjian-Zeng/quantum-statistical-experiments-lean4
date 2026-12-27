import SepStates
import SuLimits
import AnchorRate

/-! The common profiles of the selected source and target rows. -/
namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix

theorem src_profile {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (src k 1) (src k 0) s = edgeSeg ((1-t k)^k) (1/2) s := by
  let a : Fin 3 → ℝ := ![1-w k, 0, w k]
  let c : Fin 3 → ℝ := ![1/2, 1/2, 0]
  have h : HasMean (src k 1) (src k 0) s (operatorPath 1 a c s) := by
    refine ⟨1, a, c, isUnit_one, ?_, ?_, ?_, ?_, rfl⟩
    · intro i
      fin_cases i <;> simp [a] <;> linarith [w_pos hk, w_small hk]
    · intro i
      fin_cases i <;> norm_num [c]
    · simp [src, pairField]
      intro i
      fin_cases i <;> simp [a]
    · simp [src, pairField]
      intro i
      fin_cases i <;> norm_num [c]
  rw [← hasMean_trace h hs]
  simp [operatorPath, pairField, trace_diagonal, Fin.sum_univ_three, a, c, w, edgeSeg]

private def columns : Sq (Fin 2) := !![1, 1; 0, 1]

private theorem columns_unit : IsUnit columns := by
  rw [isUnit_iff_isUnit_det]
  simp [columns, det_fin_two]

private theorem columns_pair (a : Fin 2 → ℝ) :
    pairField columns a = !![(a 0 : ℂ) + (a 1 : ℂ), (a 1 : ℂ); (a 1 : ℂ), (a 1 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairField, columns, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem mix_pair (u : ℝ) :
    mix false u = pairField columns ![1-u, u/2] := by
  rw [columns_pair]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mix_eq, center, side, ← Complex.coe_smul] <;> ring

private theorem mix_profile {u v s : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (mix false u) (mix false v) s =
      edgeSeg (1-u) (1-v) s + 2 * edgeSeg (u/2) (v/2) s := by
  let a : Fin 2 → ℝ := ![1-u, u/2]
  let c : Fin 2 → ℝ := ![1-v, v/2]
  have h : HasMean (mix false u) (mix false v) s (operatorPath columns a c s) := by
    refine ⟨columns, a, c, columns_unit, ?_, ?_, mix_pair u, mix_pair v, rfl⟩
    · intro i
      fin_cases i <;> simp [a] <;> linarith [hu.1, hu.2]
    · intro i
      fin_cases i <;> simp [c] <;> linarith [hv.1, hv.2]
  rw [← hasMean_trace h hs, operatorPath, columns_pair]
  simp [trace, Fin.sum_univ_two, a, c]
  ring

private theorem reset_mix (u z : ℝ) :
    (1-z) • center + (1-(1-z)) • mix false u = mix false (z*u) := by
  rw [sub_sub_cancel, mix_eq, mix_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  ring_nf

theorem dst_profile {k : ℕ} (hk : 2 ≤ k) (b : Bool) {s z : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    commonProfile (resetRows (dst k b) 1 (1-z) 1) (resetRows (dst k b) 1 (1-z) 0) s =
      edgeSeg (1-t k) (1-z*t k) s + 2 * edgeSeg (t k/2) (z*t k/2) s := by
  rw [reset_rows_anchor]
  change commonProfile (mix false (t k))
    ((1-z) • center + (1-(1-z)) • mix false (t k)) s = _
  rw [reset_mix]
  have hu := t_pos hk
  have hv : t k ≤ 1 := by linarith [t_small hk]
  exact mix_profile ⟨hu.le, hv⟩ ⟨(mul_pos hz.1 hu).le, (mul_le_of_le_one_left hu.le hz.2.le).trans hv⟩ hs

end CatSep
