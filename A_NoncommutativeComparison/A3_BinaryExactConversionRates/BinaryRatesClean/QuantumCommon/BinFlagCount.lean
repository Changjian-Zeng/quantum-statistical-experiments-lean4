import QuantumCommon.BinFlagProjection

/-! Sharp cost of extracting the specified two-output flag by any channel. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1100000

def binFlagCount (c q : ℝ) : ℕ :=
  if c = 1 then 0 else if q = 0 then 1 else ⌈Real.log c / (-Real.log q)⌉₊

theorem binFlag_count (j : ℕ) {c q : ℝ} (hc : 1 ≤ c) (hq : 0 ≤ q) (hu : q < 1) :
    q^j ≤ 1/c ↔ binFlagCount c q ≤ j := by
  rcases hc.eq_or_lt with rfl | h
  · simp [binFlagCount, pow_le_one₀ hq hu.le]
  rw [binFlagCount, ite_eq_right h.ne']
  have hp := zero_lt_one.trans h
  rcases hq.eq_or_lt with rfl | he
  · rw [ite_eq_left rfl]
    cases j with
    | zero => simpa using (div_lt_one hp).mpr h
    | succ j => simp [hp.le]
  rw [ite_eq_right he.ne', Nat.ceil_le, div_le_iff₀ (neg_pos.mpr (Real.log_neg he hu))]
  rw [← Real.log_le_log_iff (pow_pos he j) (by positivity), Real.log_pow, one_div,
    Real.log_inv]
  constructor <;> intro h' <;> linarith only [h']

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem binFlag_pull (T : CPTPMap I G) {D : Sq G} (hd : BinaryEffect D) :
    BinaryEffect (meanDualApply T D) := by
  have hp (A : Sq G) (ha : A.PosSemidef) : (meanDualApply T A).PosSemidef :=
    Matrix.posSemidef_sum _ fun r _ => ha.conjTranspose_mul_mul_same (T.kraus r)
  refine ⟨hp _ hd.1, ?_⟩
  have he : meanDualApply T (1-D) = 1-meanDualApply T D := by
    simp only [meanDualApply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Finset.sum_sub_distrib, T.trace_preserving]
  rw [← he]
  exact hp _ hd.2

variable {X Z : Sq I} {c : ℝ}

/-- A measurement on the output of an arbitrary flag channel pulls back
to a joint test of the input, giving the necessary direction. -/
theorem binFlag_iff (j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z) (hc : 1 ≤ c) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) j) (flagSingle (repairDelta c 1)) ↔
      binMiss X Z ^ j ≤ 1/c := by
  constructor
  · rintro ⟨T,hT⟩
    let D := diagLaw (![0,1] : Fin 2 → ℝ)
    have hd : BinaryEffect D := by
      apply state_effect
      constructor
      · apply PosSemidef.diagonal
        intro i
        fin_cases i <;> norm_num
      · simp [D, diagLaw, trace_diagonal, Fin.sum_univ_two]
    have ht₀ : T.apply (tensorPowerMat X j) = flagSingle (repairDelta c 1) 0 := hT 0
    have ht₁ : T.apply (tensorPowerMat Z j) = flagSingle (repairDelta c 1) 1 := hT 1
    have eh : (meanDualApply T D * tensorPowerMat Z j).trace = 0 := by
      rw [mean_dual_pairing, ht₁]
      simp [D, flagSingle, flagLaw, diagLaw, diagonal_mul_diagonal, trace_diagonal,
        Fin.sum_univ_two]
    have ex : (meanDualApply T D * tensorPowerMat X j).trace = (repairDelta c 1:ℂ) := by
      rw [mean_dual_pairing, ht₀]
      simp [D, flagSingle, flagLaw, diagLaw, diagonal_mul_diagonal, trace_diagonal,
        Fin.sum_univ_two]
    have h := binMiss_optimal j hx hz (binFlag_pull T hd) eh
    rwa [Matrix.sub_mul, Matrix.one_mul, trace_sub, ex, tensorPowerMat_trace, hx.2, one_pow,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re, binFlag_unmarked c hc] at h
  · obtain ⟨he,heZ,heX,hq,hu⟩ := binMiss_data (Z := Z) hx
    exact binFlag_make j hx hz he heZ heX hq hu hc

theorem binFlag_count_iff (j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hc : 1 ≤ c) (h : ¬ LinearMap.range X.mulVecLin ≤ LinearMap.range Z.mulVecLin) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) j) (flagSingle (repairDelta c 1)) ↔
      binFlagCount c (binMiss X Z) ≤ j :=
  (binFlag_iff j hx hz hc).trans
    (binFlag_count j hc (binMiss_data (Z := Z) hx).2.2.2.1 (binMiss_lt hx h))

end QuantumCommon
