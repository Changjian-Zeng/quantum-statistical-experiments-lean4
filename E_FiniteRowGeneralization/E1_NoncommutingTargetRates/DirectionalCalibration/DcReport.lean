import DcReportBlocks

namespace DirectionalCalibration
open Matrix BlockDiagMemory QuantumCommon Filter

theorem report_length {b : ℕ} (hb : 0 < b) {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      k*b ≤ ⌈β*n⌉₊ ∧ (1/2 : ℝ)^k ≤ Real.exp (-c * n) := by
  let r := β / b
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : 0 < r := div_pos hβ hb'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨r/2 * Real.log 2,by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (2/r)
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  have h2 : 2 < r*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr hn))
  let k := ⌊r * n⌋₊
  have hk : (r * n)/2 ≤ k := by
    have h : r*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨k,?_,?_⟩
  · have h : (k : ℝ) * b ≤ (⌈β*n⌉₊ : ℝ) := by
      refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ r * n)) hb'.le).trans ?_
      rw [mul_right_comm,show r*b = β from div_mul_cancel₀ _ hb'.ne']
      exact Nat.le_ceil _
    exact_mod_cast h
  · conv_lhs => rw [one_div,inv_pow,← Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_nat_mul, ← Real.exp_neg]
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk hl.le]

variable {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    {X : T → Matrix I I ℂ}

theorem amplify_report (hx : ∀ i, IsQuantumState (X i))
    (h : ∃ b : ℕ, 0 < b ∧ ∃ p : T → (Unit ⊕ T) → ℝ,
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a,p i a = 1) ∧ (∀ i, 15/16 ≤ p i (.inr i)) ∧
      (∀ i j, p i (.inr j) ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) b)
        (fun i => diagonal (fun a => (p i a : ℂ))))
    {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ p : T → (Unit ⊕ T) → ℝ,
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a,p i a = 1) ∧
      (∀ i, 1 - Real.exp (-c * n) ≤ p i (.inr i)) ∧
      (∀ i j, p i (.inr j) ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      Exact (fun i => tensorPowerMat (X i) ⌈β * n⌉₊)
        (fun i => diagonal (fun a => (p i a : ℂ))) := by
  obtain ⟨b,hb,p,hp,hs,ha,hd,he⟩ := h
  obtain ⟨c,hc,ht⟩ := report_length hb hβ
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨k,hk,hr⟩ := hn
  obtain ⟨q,hq,hu,hv,hw,hf⟩ := report_blocks hp hs ha hd he k
  exact ⟨q,hq,hu,fun i => (sub_le_sub_left hr 1).trans (hv i),hw,
    exact_trans (discard_power X (fun i => (hx i).2) hk) hf⟩

end DirectionalCalibration
