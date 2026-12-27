import DirectionalCalibration
import SymmetricCondition

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

variable {T I J H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]

scoped notation "KCol" => (fun {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : CPMap ι κ) =>
    Matrix.of (fun (r : Fin (CPMap.krausLen P) × κ) (c : ι) =>
      CPMap.kraus P (Prod.fst r) (Prod.snd r) c))

theorem column_gram (P : CPMap I J) : (KCol P)ᴴ * KCol P = P.krausSum := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
    CPMap.krausSum,Matrix.sum_apply,Matrix.of_apply]

theorem branch_positive (P : CPMap I J) : P.krausSum.PosSemidef := by
  rw [← column_gram]
  exact posSemidef_conjTranspose_mul_self _

theorem column_limit {P : CPMap I J} (hp : P.krausSum ≤ 1) : ‖KCol P‖ ≤ 1 := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (branch_positive P).nonneg).mpr hp
  rw [← column_gram,l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

theorem column_square (K : Matrix H I ℂ) :
    ‖K‖ ^ 2 ≤ (Kᴴ * K).trace.re := by
  have hp := posSemidef_conjTranspose_mul_self K
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (posSemidef_trace_re_nonneg hp) hp.nonneg).mpr
  simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using
    (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one hp)

theorem column_on_space (K : Matrix H I ℂ) (P X : Sq I) (h : Pᴴ = P)
    (hi : P * P = P) {c : ℝ} (hp : P ≤ (c:ℂ) • X) :
    ‖K * P‖ ^ 2 ≤ c * (Kᴴ * K * X).trace.re := by
  apply (column_square _).trans
  rw [Matrix.conjTranspose_mul,h,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,hi,Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
  have ht := reserve_trace _ _ _ (posSemidef_conjTranspose_mul_self K) hp
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at ht
  exact ht

omit [DecidableEq I] in
theorem projection_positive {P : Sq I} (h : Pᴴ = P) (hi : P * P = P) : P.PosSemidef := by
  simpa only [h,hi] using posSemidef_conjTranspose_mul_self P

theorem trim_row_bound (X : Sq I) (hx : IsQuantumState X) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, ∀ (H : Type) [Fintype H] (K : Matrix H (Fin n → I) ℂ),
      ‖K * Tens n (Ortho (LinearMap.range X.mulVecLin))‖ ^ 2 ≤
        c ^ n * (Kᴴ * K * tensorPowerMat X n).trace.re := by
  let P := Ortho (LinearMap.range X.mulVecLin)
  obtain ⟨h,hi,hr⟩ := ortho_spec (LinearMap.range X.mulVecLin)
  have hp : P.PosSemidef := projection_positive h hi
  obtain ⟨c,hc,hl⟩ := calib_dominated hp hx.1 hr.le
  refine ⟨c+1,by linarith,?_⟩
  intro n H _ K
  have hq : P ≤ ((c+1:ℝ):ℂ) • X :=
    hl.trans (smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr
      (le_add_of_nonneg_right zero_le_one)) hx.1.nonneg)
  have hu := indexOrder_tensor_mono hp (Matrix.le_iff.mp hq) n
  rw [reserve_power_scale] at hu
  apply column_on_space K _ _ (by rw [← tens_star,h]) (by rw [← tens_mul,hi])
  exact Matrix.le_iff.mpr hu

scoped notation "SpanCut" => (fun {τ ι : Type} [Fintype ι]
    (X : τ → Sq ι) (n : ℕ) (s : Finset τ) =>
    Ortho (⨆ i ∈ s, PowSpace n (LinearMap.range (Matrix.mulVecLin (X i)))))

theorem trim_column_bound [Finite T] (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : Finset T,
      ∀ (H : Type) [Fintype H] (K : Matrix H (Fin n → I) ℂ),
      ∀ η : ℝ, 0 ≤ η → (∀ i ∈ s, (Kᴴ * K * tensorPowerMat (X i) n).trace.re ≤ η) →
      ‖K * SpanCut X n s‖ ≤ C ^ n * √η := by
  classical
  choose c hc hb using fun i => trim_row_bound (X i) (hx i)
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  let B := max 1 D
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨A,hA,ha⟩ := symmetric_condition (fun i => LinearMap.range (X i).mulVecLin)
  refine ⟨A*B,one_le_mul_of_one_le_of_one_le hA hB,?_⟩
  intro n hn s H _ K η hη ht
  apply (ha n hn s H K).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans hA) n)
  let z : ℝ≥0 := ⟨B ^ n * √η,by positivity⟩
  refine NNReal.coe_le_coe.mpr (show _ ≤ z from Finset.sup_le fun i hi => ?_)
  apply NNReal.coe_le_coe.mp
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) z.coe_nonneg
  apply (hb i n H K).trans
  change _ ≤ (B ^ n * √η) ^ 2
  rw [mul_pow,Real.sq_sqrt hη]
  have hle : c i ≤ B := (hD (Set.mem_range_self i)).trans (le_max_right _ _)
  have hl := pow_le_pow_left₀ (zero_le_one.trans (hc i)) hle n
  exact (mul_le_mul_of_nonneg_left (ht i hi) (pow_nonneg (zero_le_one.trans (hc i)) n)).trans
    (mul_le_mul_of_nonneg_right (hl.trans (le_self_pow₀ (one_le_pow₀ hB) (by decide))) hη)

omit [DecidableEq I] in
theorem trim_column_kills (X : T → Sq I) (n : ℕ) (s : Finset T) (i : T) (hi : i ∈ s) :
    SpanCut X n s * tensorPowerMat (X i) n = tensorPowerMat (X i) n := by
  let S := ⨆ j ∈ s, PowSpace n (LinearMap.range (X j).mulVecLin)
  have h : LinearMap.range (tensorPowerMat (X i) n).mulVecLin ≤ S := by
    rw [show tensorPowerMat (X i) n = Tens n (X i) from rfl,tensor_range]
    exact le_iSup₂ (f := fun j (_ : j ∈ s) => PowSpace n (LinearMap.range (X j).mulVecLin)) i hi
  apply Matrix.mulVec_injective
  funext v
  have hmem : tensorPowerMat (X i) n *ᵥ v ∈ LinearMap.range (Ortho S).mulVecLin := by
    rw [(ortho_spec S).2.2]
    exact h ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := hmem
  change Ortho S *ᵥ w = _ at hw
  rw [← Matrix.mulVec_mulVec,← hw,Matrix.mulVec_mulVec,(ortho_spec S).2.1]

end CentralTargetRates
