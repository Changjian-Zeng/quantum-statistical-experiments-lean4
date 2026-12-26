import QuantumCommon.MeanBlockFid
import QuantumCommon.EdgeCritical
import QuantumCommon.BlockRate

/-! Fidelity bounds at finite and eventual rates. No stability hypothesis
is used, so the catalyst can be chosen anew at each input length. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

theorem mean_fid_critical : rootFidelity criticalA criticalB = 4/5 := by
  let t := Real.sqrt (1/5)
  let S := diagonal ![2*(t:ℂ), (t:ℂ)]
  let D := diagonal ![(2/5:ℂ), (2/5:ℂ)]
  have ht : (t:ℂ)^2 = 1/5 := by
    rw [← Complex.ofReal_pow,show t^2 = 1/5 from Real.sq_sqrt (by norm_num)]
    norm_num
  have ht' : 0 ≤ (t:ℂ) := Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _,rfl⟩
  have hS : S.PosSemidef := by
    unfold S
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · exact mul_nonneg (by norm_num) ht'
    · exact ht'
  have hD : D.PosSemidef := by
    unfold D
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> exact div_nonneg (by norm_num) (by norm_num)
  have e : S^2 = criticalA := by
    unfold S criticalA bernState
    rw [sq,diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num [bernLaw]
    · linear_combination 4 * ht
    · linear_combination ht
  have g : D^2 = S * criticalB * S := by
    unfold D S criticalB bernState
    rw [sq,diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num [bernLaw] <;> linear_combination (-4/5) * ht
  have h := CFC.sqrt_sq S hS.nonneg
  have k := CFC.sqrt_sq D hD.nonneg
  rw [e] at h
  rw [g] at k
  rw [rootFidelity,h,k]
  norm_num [D,trace_diagonal,Fin.sum_univ_two]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {a b r : ℝ}

theorem mean_power_slopes {F : ℕ → ℕ → Prop}
    (ha : 0 < a) (hb : 0 < b) (hb' : b < 1)
    (hf : ∀ n m, F n m → a^n ≤ b^m) :
    Real.log a / Real.log b ∈ upperBounds (blockSlopes F) := by
  rintro _ ⟨n,m,hn,h,rfl⟩
  have g := Real.log_le_log (pow_pos ha n) (hf n m h)
  rw [Real.log_pow,Real.log_pow] at g
  rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)),div_mul_eq_mul_div,
    le_div_iff_of_neg (Real.log_neg hb hb')]
  linarith

theorem overlap_fidelity_slopes (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hu : a ≤ rootFidelity (X 0) (X 1)) (hv : rootFidelity (Y 0) (Y 1) ≤ b)
    (hb : 0 < b) (hb' : b < 1) :
    Real.log a / Real.log b ∈ upperBounds (blockSlopes (overlapBlocks X Y)) := by
  apply mean_power_slopes ha hb hb'
  intro n m h
  exact (pow_le_pow_left₀ ha.le hu n).trans ((overlap_fidelity_order hx hy h).trans
    (pow_le_pow_left₀ (rootFidelity_nonneg _ _) hv m))

theorem overlap_fidelity_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hu : a ≤ rootFidelity (X 0) (X 1)) (hv : rootFidelity (Y 0) (Y 1) ≤ b)
    (hb : 0 < b) (hb' : b < 1) (hr : r ∈ eventualRates (overlapBlocks X Y)) :
    r ≤ Real.log a / Real.log b :=
  eventual_le_block_bound (overlap_fidelity_slopes hx hy ha hu hv hb hb') hr.2

end QuantumCommon