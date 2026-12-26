import QuantumCommon.OrderShortCritical
import QuantumCommon.EdgeRateScalar

/-! On the endpoint-equality face the secondary scale gives a complete
criterion for a cross source, including the empty block. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

theorem short_beta_iff {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    {x y : ℝ} {n m : ℕ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : x^n = commonProfile A B 0 ^ m) :
    let X := crossPair x y
    let Y := binaryRows A B
    (plainBlocks X Y n m ↔ y^n ≤ shortBeta A B ^ m) ∧
    (sharedBlocks X Y n m ↔ y^n ≤ shortBeta A B ^ m) ∧
    (overlapBlocks X Y n m ↔ y^n ≤ shortBeta A B ^ m) := by
  intro X Y
  have e := nonorth_endpoint_cancel hx hy ha hb (Or.inl he)
  have f : plainBlocks X Y n m ↔ y^n ≤ shortBeta A B ^ m := by
    have h₁ : commonProfile (tpow A m) (tpow B m) 0 = x^n := by
      rw [profile_tpow ha.1 hb.1 m ⟨le_rfl,zero_le_one⟩,he]
    have h₂ := short_beta_max (tpow_psd ha.1 m) (tpow_psd hb.1 m)
      (show 0 < commonProfile (tpow A m) (tpow B m) 0 by rw [h₁]; exact pow_pos hx.1 n)
    unfold X Y
    rw [ordinary_iff_order ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ ha hb,
      ← short_beta_power ha.1 hb.1]
    constructor
    · rintro ⟨W,hw,hA,hB⟩
      refine h₂.2 ⟨?_,pow_pos hy.1 n,W,hw,?_,hB⟩
      · rw [h₁]; exact pow_pos hx.1 n
      · rwa [h₁]
    · intro h
      obtain ⟨_,_,W,hw,hA,hB⟩ := h₂.1
      rw [h₁] at hA
      have hu := hw.1.smul (show (0:ℂ) ≤ (shortBeta (tpow A m) (tpow B m):ℂ) -
        ((y^n:ℝ):ℂ) by exact_mod_cast sub_nonneg.mpr h)
      rw [sub_smul] at hu
      refine ⟨W,hw,hA,?_⟩
      simpa only [sub_add_sub_cancel] using hB.add hu
  exact ⟨f,⟨fun h => f.mp (e.mp (overlap_contains_shared h)),
    fun h => ordinary_shared (f.mpr h)⟩,e.trans f⟩

theorem short_critical_linear (n m : ℕ) :
    let X := crossPair 1 (1/3)
    let Y := binaryRows criticalA criticalB
    let r := log 3/log 4
    (plainBlocks X Y n m ↔ (m:ℝ) ≤ r*n) ∧
    (sharedBlocks X Y n m ↔ (m:ℝ) ≤ r*n) ∧
    (overlapBlocks X Y n m ↔ (m:ℝ) ≤ r*n) := by
  have hx : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have hy : (1/3:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have he : (1:ℝ)^n = commonProfile criticalA criticalB 0 ^ m := by
    rw [critical_zero,one_pow,one_pow]
  have h := short_beta_iff hx hy criticalA_state criticalB_state he
  have hf : (1/3:ℝ)^n ≤ shortBeta criticalA criticalB ^ m ↔
      (m:ℝ) ≤ log 3/log 4*n := by
    rw [short_beta_critical,edge_power_linear hy.1 (by norm_num) (by norm_num),
      one_div,one_div,log_inv,log_inv,neg_div_neg_eq]
  exact ⟨h.1.trans hf,h.2.1.trans hf,h.2.2.trans hf⟩

private theorem short_rates {F : ℕ → ℕ → Prop}
    (h : ∀ n m : ℕ, F n m ↔ (m:ℝ) ≤ log 3/log 4*n) :
    eventualRates F = Set.Icc 0 (log 3/log 4) := by
  have hr : 0 ≤ log 3/log 4 :=
    div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  ext r
  change (0 ≤ r ∧ EventuallyFloor F r) ↔ (0 ≤ r ∧ r ≤ log 3/log 4)
  rw [linear_eventual_iff hr h r]

theorem short_critical_rates :
    let X := crossPair 1 (1/3)
    let Y := binaryRows criticalA criticalB
    let r := log 3/log 4
    r < 1 ∧ eventualRates (plainBlocks X Y) = Set.Icc 0 r ∧
      eventualRates (sharedBlocks X Y) = Set.Icc 0 r ∧
      eventualRates (overlapBlocks X Y) = Set.Icc 0 r := by
  exact ⟨(div_lt_one (log_pos (by norm_num))).mpr
    ((log_lt_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)),
    short_rates (fun n m => (short_critical_linear n m).1),
    short_rates (fun n m => (short_critical_linear n m).2.1),
    short_rates (fun n m => (short_critical_linear n m).2.2)⟩

end QuantumCommon
