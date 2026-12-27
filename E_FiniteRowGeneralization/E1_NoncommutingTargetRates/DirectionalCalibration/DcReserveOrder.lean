import DcReserveRate
import QuantumCommon.MaskShort

namespace DirectionalCalibration
open Matrix Finset QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder ENNReal

variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem reserve_power_form (M : Sq I) (v : I → ℂ) (m : ℕ) :
    star (wordVec v m) ⬝ᵥ tensorPowerMat M m *ᵥ wordVec v m = (star v ⬝ᵥ M *ᵥ v) ^ m := by
  have h : tensorPowerMat M m *ᵥ wordVec v m = wordVec (M *ᵥ v) m := by
    funext x
    simp only [Matrix.mulVec,dotProduct,tensorPowerMat_apply,wordVec,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun t j => M (x t) j * v j)).symm
  rw [h,wordVec_dot]

omit [DecidableEq I] in
theorem reserve_power_reflect {M N : Sq I} (hM : M.PosSemidef) (hN : N.PosSemidef)
    {m : ℕ} (hm : 0 < m) (h : tensorPowerMat M m ≤ tensorPowerMat N m) : M ≤ N := by
  apply Matrix.le_iff.mpr
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hN.1.sub hM.1) fun v => ?_
  have he := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (wordVec v m)
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,reserve_power_form,reserve_power_form] at he
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg]
  have hxy : ∀ z : ℂ, 0 ≤ z → z = (z.re : ℂ) :=
    fun z hz => Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm
  rw [hxy _ (hM.dotProduct_mulVec_nonneg v),hxy _ (hN.dotProduct_mulVec_nonneg v),
    ← Complex.ofReal_pow,← Complex.ofReal_pow] at he
  refine Complex.le_def.mpr ⟨?_,(herm_quad_im_zero hM.1 v).trans (herm_quad_im_zero hN.1 v).symm⟩
  exact le_of_pow_le_pow_left₀ hm.ne' (hN.re_dotProduct_nonneg v) (Complex.re_le_re he)

omit [Fintype I] [DecidableEq I] in
theorem reserve_power_scale (M : Sq I) (c : ℝ) (n : ℕ) :
    tensorPowerMat ((c:ℂ) • M) n = ((c ^ n : ℝ) : ℂ) • tensorPowerMat M n := by
  ext x y
  simp [tensorPowerMat_apply,prod_mul_distrib]

theorem reserve_order_step (X : T → Sq I) (Z : T → Sq J) (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) {n m q : ℕ} (hm : 0 < m) (hn : n ≤ q*m)
    (he : plainBlocks X Z n m) {c : ℝ} (hc : 1 ≤ c) (i j : T) (h : X i ≤ (c:ℂ) • X j) :
    Z i ≤ ((c^q:ℝ):ℂ) • Z j := by
  obtain ⟨Φ,hΦ⟩ := he
  have hpow := indexOrder_tensor_mono (hx i).1 (Matrix.le_iff.mp h) n
  have hle := Φ.apply_loewnerLE hpow
  rw [reserve_power_scale,Φ.apply_smul,hΦ,hΦ] at hle
  have hp : (0:ℂ) ≤ ((c^q:ℝ):ℂ) := Complex.nonneg_iff.mpr
    ⟨pow_nonneg (zero_le_one.trans hc) _,rfl⟩
  apply reserve_power_reflect (hz i).1 ((hz j).1.smul hp) hm
  rw [reserve_power_scale,← pow_mul]
  exact (show tensorPowerMat (Z i) m ≤ ((c ^ n : ℝ) : ℂ) • tensorPowerMat (Z j) m from hle).trans
    (smul_le_smul_of_nonneg_right (Complex.le_def.mpr ⟨pow_le_pow_right₀ hc hn,rfl⟩)
      (tensorPowerMat_posSemidef (hz j).1 m).nonneg)

variable [Fintype T] {X : T → Sq I} {Y : T → Sq J}

theorem positive_order (hx : ∀ i, IsQuantumState (X i)) (hr : 0 < freeRate X Y) :
    ∃ q : ℕ, 0 < q ∧ ∀ c : ℝ, 1 ≤ c → ∀ i j, X i ≤ (c:ℂ) • X j →
      Y i ≤ ((c^q:ℝ):ℂ) • Y j := by
  obtain ⟨q,hq,h⟩ := reserve_near_slope X Y hx hr
  refine ⟨q,hq,?_⟩
  intro c hc i j hle
  refine le_of_tendsto_of_tendsto_of_frequently
    ((continuous_apply i).tendsto Y) (((continuous_apply j).const_smul ((c^q:ℝ):ℂ)).tendsto Y) ?_
  apply h.mono
  rintro Z ⟨hz,z,⟨n,m,hn,he,rfl⟩,hlt⟩
  have hnm : n < q*m := by
    have g := (div_lt_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)).mp hlt
    rw [one_mul,mul_comm] at g
    exact_mod_cast g
  have hm : 0 < m := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at hnm
    omega
  exact reserve_order_step X Z hx hz hm hnm.le he hc i j hle

theorem positive_support (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < freeRate X Y) (i j : T)
    (h : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin) :
    LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin := by
  obtain ⟨q,_,hq⟩ := positive_order hx hr
  obtain ⟨c,hc,hle⟩ := calib_dominated (hx i).1 (hx j).1 h
  have h' : (c:ℂ) ≤ ((c+1:ℝ):ℂ) := Complex.le_def.mpr ⟨le_add_of_nonneg_right zero_le_one,rfl⟩
  have hle' := hle.trans (smul_le_smul_of_nonneg_right h' (hx j).1.nonneg)
  apply range_le_of_scaled_bound (hy i).1 (hy j).1 (t := Real.log ((c+1)^q))
  rw [Real.exp_log (by positivity)]
  exact Matrix.le_iff.mp (hq (c+1) (by linarith) i j hle')

theorem positive_equal (hx : ∀ i, IsQuantumState (X i)) (hr : 0 < freeRate X Y)
    (i j : T) (h : X i = X j) : Y i = Y j := by
  obtain ⟨q,_,hq⟩ := positive_order hx hr
  have g := hq 1 le_rfl
  simp only [one_pow,Complex.ofReal_one,one_smul] at g
  exact le_antisymm (g i j h.le) (g j i h.ge)

theorem reserve_at_positive {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hx : ∀ i, IsQuantumState (X i)) (hr : 0 < freeRate X Y)
    (B : T → Sq D) (hread : Exact Y B)
    (A : T → Set D) (hB : ∀ i d, d ∉ A i → B i d d = 0)
    (τ : D → Sq J) (ht : ∀ a, IsQuantumState (τ a))
    (hs : ∀ i a, a ∈ A i → LinearMap.range (τ a).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : T → D → ℂ,
      Exact (fun i => tensorPowerMat (X i) b) (fun i => diagonal (p i)) ∧
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧ (∀ i a, a ∉ A i → p i a = 0) ∧
      ∀ k : ℕ, let Z := fun i => ∑ a, p i a • tensorPowerMat (τ a) k
        Exact (fun i => tensorPowerMat (X i) b) Z ∧
        (∀ i, IsQuantumState (Z i)) ∧
        ∀ i, LinearMap.range (Z i).mulVecLin ≤
          LinearMap.range (tensorPowerMat (Y i) k).mulVecLin :=
  reserve_states X hx A (reserve_common X Y hx hr B hread A hB) Y τ ht hs

end DirectionalCalibration
