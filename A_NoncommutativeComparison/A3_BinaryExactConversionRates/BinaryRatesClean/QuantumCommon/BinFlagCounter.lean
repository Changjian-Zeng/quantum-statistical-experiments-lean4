import QuantumCommon.BinFlagProjection
import QuantumCommon.BinStartSupply

/-! The sharp flag threshold does not constrain general channels preparing
the same two rows. The separation holds at every positive order. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem binFlagProj_unique {I : Type} [Fintype I] [DecidableEq I] {Z P : Sq I}
    (hp : P.IsHermitian) (hf : P * Z = Z) (hr : ∃ R, P = Z * R) :
    binFlagProj Z = P := by
  obtain ⟨S,hs⟩ := binFlagProj_factor Z
  obtain ⟨R,hr⟩ := hr
  have h₁ : P * binFlagProj Z = binFlagProj Z := by
    rw [hs, ← Matrix.mul_assoc, hf]
  have h₂ : binFlagProj Z * P = P := by
    rw [hr, ← Matrix.mul_assoc, binFlagProj_fix]
  have h := congrArg Matrix.conjTranspose h₂
  rw [conjTranspose_mul, hp.eq, (binFlagProj_effect Z).1.1.eq, h₁] at h
  exact h

theorem binFlagProj_anchor (N : ℕ) :
    binFlagProj (vecProj (binAnchor N)) = vecProj (binAnchor N) := by
  apply binFlagProj_unique (vecProj_isHermitian _)
  · rw [vecProj, vecMulVec_mul_vecMulVec, binAnchor_unit, one_smul]
  · exact ⟨1,(Matrix.mul_one _).symm⟩

theorem binFlag_inverse_moment (N j : ℕ) :
    binMean N (fun i => ((2:ℝ)^i)⁻¹) j = (3/4:ℝ)^N * ((2:ℝ)^j)⁻¹ := by
  induction N generalizing j with
  | zero => simp [binMean, binWeight]
  | succ N ih =>
    rw [binMean_succ, ih, ih, pow_succ, pow_succ, mul_inv]
    ring

theorem binFlag_overlap (N : ℕ) :
    binMiss (realDiag (binAux N)) (vecProj (binAnchor N)) = (3/4)^N / binNorm N := by
  have h : (∑ i : Fin (N+1), binWeight N i.val * binAux N i) =
      (3/4)^N / binNorm N := by
    unfold binAux
    rw [Fin.sum_univ_eq_sum_range (fun i => binWeight N i * (2^i * binNorm N)⁻¹)]
    simp only [mul_inv, ← mul_assoc, ← sum_mul]
    have ht := binFlag_inverse_moment N 0
    simp only [binMean, zero_add, pow_zero, inv_one, mul_one] at ht
    rw [ht, div_eq_mul_inv _ (binNorm N)]
  rw [binMiss, binFlagProj_anchor, trace_mul_comm, vecProj, Matrix.mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm, ← h]
  have e : star (binAnchor N) ⬝ᵥ (realDiag (binAux N) *ᵥ binAnchor N) =
      ((∑ i : Fin (N+1), binWeight N i.val * binAux N i : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    simp only [realDiag, mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul]
    rw [← binAnchor_weight N i]
    ring
  rw [e, Complex.ofReal_re]

theorem binFlag_gap (N : ℕ) (hN : 0 < N) :
    1 / (binNorm N * (3/2)^N) <
      binMiss (realDiag (binAux N)) (vecProj (binAnchor N)) := by
  have hn := binNorm_pos N
  have h : (1:ℝ) < (3/4:ℝ)^N * (3/2:ℝ)^N := by
    rw [← mul_pow]
    exact one_lt_pow₀ (by norm_num) hN.ne'
  rw [binFlag_overlap, div_lt_div_iff₀ (by positivity) hn]
  linarith only [mul_lt_mul_of_pos_left h hn]

/-- A single source copy suffices while even the best one-sided test
on that copy misses too often for flag-based preparation. -/
theorem binFlag_counter (N : ℕ) (hN : 0 < N) :
    let X := realDiag (binAux N)
    let Z := vecProj (binAnchor N)
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) 1) ![X,Z] ∧
      ¬ Exact (flagSingle (1-binMiss X Z)) ![X,Z] := by
  intro X Z
  obtain ⟨_,_,_,hq,hu⟩ := binMiss_data (Z := Z) (X := X) (binStart_states N 0)
  exact ⟨single_copy_out _, fun h => (binFlag_gap N hN).not_ge
    ((binStart_flag_iff N hq hu).mp h)⟩

end QuantumCommon
