import QuantumCommon.OrderShortCritical

/-! A strict profile inequality away from the only saturated endpoint. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

private theorem short_exp_le (a b : ℝ) : (a-b+1)*exp b ≤ exp a := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
  rwa [← exp_add,sub_add_cancel] at h

theorem short_spectral_critical {s : ℝ} (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    edgeSeg 1 (1/3) s < commonProfile criticalA criticalB s := by
  rw [critical_profile ⟨hs.1.le,hs.2⟩,edgeSeg,ite_eq_left (by constructor <;> norm_num),
    one_mul,div_one,one_div,log_inv,← exp_neg]
  have hu : log ((4:ℝ)^3) < log ((3:ℝ)^5) :=
    (log_lt_log_iff (by norm_num) (by norm_num)).2 (by norm_num)
  rw [log_pow,log_pow] at hu
  norm_num at hu
  have h := mul_pos (mul_pos hs.1 (sub_pos.mpr hu)) (exp_pos (s * -log 3))
  linarith only [h, short_exp_le (-(s*log 4)) (s * -log 3),
    short_exp_le (s*log 4) (s * -log 3)]

theorem short_critical_strict {x y s : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    commonProfile (crossLeft x) (crossRight (y/3)) s <
      commonProfile (criticalA ⊗ₖ crossLeft x) (criticalB ⊗ₖ crossRight y) s := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have h : y/3 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [hy.1,hy.2]
  rw [profile_tensor criticalA_state.1 criticalB_state.1 (crossLeft_state hx').1
    (crossRight_state hy').1 hs',cross_profile hx' h hs',cross_profile hx' hy' hs']
  have e : edgeSeg x (y/3) s = edgeSeg 1 (1/3) s * edgeSeg x y s := by
    rw [edgeSeg,ite_eq_left ⟨hx.1,div_pos hy.1 (by norm_num)⟩,edgeSeg,
      ite_eq_left (by constructor <;> norm_num),edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩,one_mul,div_one,
      show y/3/x = 1/3*(y/x) by ring,log_mul (by norm_num) (div_pos hy.1 hx.1).ne',
      mul_add,exp_add]
    ring
  rw [e]
  refine mul_lt_mul_of_pos_right (short_spectral_critical hs) ?_
  rw [edgeSeg,ite_eq_left ⟨hx.1,hy.1⟩]
  exact mul_pos hx.1 (exp_pos _)

theorem short_critical_no_overlap (n : ℕ) (hn : 0 < n) :
    ¬ overlapBlocks (crossPair 1 (1/3)) (binaryRows criticalA criticalB) n n := by
  have hx : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have hy : (1/3:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> norm_num
  intro h
  have hu := short_beta_mono criticalA_state criticalB_state
    (crossLeft_state (x:=1) ⟨hx.1.le,hx.2⟩) (crossRight_state (x:=1/3) ⟨hy.1.le,hy.2⟩)
    hn hn h (by rw [(cross_endpoint hx hy).1,critical_zero])
  rw [short_beta_critical,short_beta_cross hx hy] at hu
  exact (pow_lt_pow_left₀ (by norm_num : (1/4:ℝ) < 1/3) (by norm_num) hn.ne').not_ge hu

theorem short_spectral_gap {x y : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    let A := criticalA ⊗ₖ crossLeft x
    let B := criticalB ⊗ₖ crossRight y
    IsQuantumState A ∧ IsQuantumState B ∧
    commonProfile A B 0 = x ∧
    commonProfile (crossLeft x) (crossRight (y/3)) 0 = x ∧
    (∀ s ∈ Set.Ioc (0:ℝ) 1, commonProfile (crossLeft x) (crossRight (y/3)) s <
      commonProfile A B s) ∧
    shortBeta A B = y/4 ∧ shortBeta (crossLeft x) (crossRight (y/3)) = y/3 ∧
    ∀ n : ℕ, 0 < n → ¬ overlapBlocks (crossPair x (y/3)) (binaryRows A B) n n := by
  intro A B
  have hy' : y/3 ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> linarith [hy.1,hy.2]
  have hC := crossLeft_state (x:=x) ⟨hx.1.le,hx.2⟩
  have hD := crossRight_state (x:=y) ⟨hy.1.le,hy.2⟩
  have ha : IsQuantumState A := ⟨criticalA_state.1.kronecker hC.1,by
    unfold A
    rw [trace_kronecker,
      criticalA_state.2,hC.2,one_mul]⟩
  have hb : IsQuantumState B := ⟨criticalB_state.1.kronecker hD.1,by
    unfold B
    rw [trace_kronecker,criticalB_state.2,hD.2,one_mul]⟩
  have e : commonProfile A B 0 = x := by
    unfold A B
    rw [profile_tensor criticalA_state.1 criticalB_state.1 hC.1 hD.1
      (Set.left_mem_Icc.mpr zero_le_one),critical_zero,one_mul,(cross_endpoint hx hy).1]
  have eb : shortBeta A B = y/4 := by
    unfold A B
    rw [short_beta_tensor criticalA_state.1 criticalB_state.1 hC.1 hD.1,
      short_beta_critical,short_beta_cross hx hy]
    ring
  refine ⟨ha,hb,e,(cross_endpoint hx hy').1,fun _ hs => short_critical_strict hx hy hs,
    eb,short_beta_cross hx hy',?_⟩
  intro n hn h
  have hu := short_beta_mono ha hb hC (crossRight_state (x:=y/3) ⟨hy'.1.le,hy'.2⟩)
    hn hn h (by rw [(cross_endpoint hx hy').1,e])
  rw [eb,short_beta_cross hx hy'] at hu
  exact (pow_lt_pow_left₀ (by linarith [hy.1] : y/4 < y/3) (by linarith [hy.1])
    hn.ne').not_ge hu

end QuantumCommon
