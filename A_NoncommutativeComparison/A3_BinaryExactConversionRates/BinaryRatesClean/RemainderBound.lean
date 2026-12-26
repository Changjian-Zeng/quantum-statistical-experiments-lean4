import RemainderGram

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {s u : ℝ} {X Y K : Sq D}

theorem statistic_smul (s c : ℝ) (X : Sq D) {T : Sq (I × D)} (ht : T.PosSemidef) :
    statistic s (c • X) T = (c*c)^((1-s)⁻¹) * statistic s X T := by
  rw [statistic,statistic,kronecker_smul,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    powSum_scale (ht.mul_mul_conjTranspose_same _) (mul_self_nonneg c)]

theorem scalar_split (hs : 0 < s) (hu : s < 1) (hp : 0 < u) {c : ℝ} (hc : 0 < c) :
    ∃ z : ℝ, 0 < z ∧
      (exp (-s*u/2)*exp (-s*u/2))^((1-s)⁻¹) + (z*z)^((1-s)⁻¹)*c ≤ 1 := by
  let p := (1-s)⁻¹
  have pp : 0 < p := inv_pos.mpr (sub_pos.mpr hu)
  let a := exp (-s*u/2)*exp (-s*u/2)
  have al : a < 1 := by
    unfold a
    rw [← exp_add,add_halves,exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hp
  have ap : a^p < 1 := rpow_lt_one (show 0 ≤ a by unfold a; positivity) al pp
  let b := (1-a^p)/c
  have bp : 0 < b := div_pos (sub_pos.mpr ap) hc
  refine ⟨Real.sqrt (b^(p⁻¹)),Real.sqrt_pos.mpr (rpow_pos_of_pos bp _),?_⟩
  change a^p + (Real.sqrt (b^(p⁻¹))*Real.sqrt (b^(p⁻¹)))^p*c ≤ 1
  rw [Real.mul_self_sqrt (rpow_nonneg bp.le _),← rpow_mul bp.le,
    inv_mul_cancel₀ pp.ne',rpow_one,show b = (1-a^p)/c from rfl,
    div_mul_cancel₀ _ hc.ne',add_sub_cancel]

theorem remainder_bound (hx : X.PosDef) (hs : 0 < s) (hu : s < 1)
    (hp : 0 < u) (L : Sq D) :
    ∃ z : ℝ, 0 < z ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)),
      T.PosSemidef → statistic s (exp (-s*u/2) • X) T +
        statistic s ((z • (1:Sq D))*L) T ≤ statistic s X T := by
  obtain ⟨c,hc,b⟩ := statistic_bound hx hs hu L
  obtain ⟨z,hz,k⟩ := scalar_split hs hu hp hc
  refine ⟨z,hz,?_⟩
  intro J fj dj T ht
  rw [Matrix.smul_mul,Matrix.one_mul,statistic_smul _ _ _ ht,statistic_smul _ _ _ ht]
  have le := mul_le_mul_of_nonneg_right k (statistic_nonneg ht s X)
  rw [add_mul,one_mul,mul_assoc _ c] at le
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (b J T ht)
    (rpow_nonneg (mul_self_nonneg z) _))) le

theorem remainder_scaled (hx : X.PosDef) (h : (Y*K)ᴴ*(Y*K) ≤ Xᴴ*X)
    (hs : 0 < s) (hu : s < 1) (hp : 0 < u) (L : Sq D) :
    ∃ z : ℝ, 0 < z ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)),
      T.PosSemidef → statistic s ((exp (-s*u/2) • Y)*K) T +
        statistic s ((z • (1:Sq D))*L) T ≤ statistic s X T := by
  obtain ⟨z,hz,b⟩ := remainder_bound hx hs hu hp L
  refine ⟨z,hz,?_⟩
  intro J fj dj T ht
  refine le_trans (add_le_add ?_ le_rfl) (b J T ht)
  rw [Matrix.smul_mul,statistic_smul _ _ _ ht,statistic_smul _ _ _ ht]
  exact mul_le_mul_of_nonneg_left (statistic_le_gram h hu ht)
    (rpow_nonneg (mul_self_nonneg _) _)

end CongruentForms
#print axioms CongruentForms.statistic_smul
#print axioms CongruentForms.scalar_split
#print axioms CongruentForms.remainder_bound
#print axioms CongruentForms.remainder_scaled
