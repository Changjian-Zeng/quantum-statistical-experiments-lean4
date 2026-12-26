import QuantumCommon.MeanOverlap
import QuantumCommon.MeanDualBeta
import QuantumCommon.MeanDualPositive
import QuantumCommon.MeanBlockClassic
import QuantumCommon.OrderComparison
import QuantumCommon.Parallel

/-! The full-rank pair can retain the entire path and both secondary
weights, while even assisted reverse rates are arbitrarily small. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {u v : ℝ}

theorem mean_close_columns {z : ℝ} (hz : 0 < z) (hl : z < 1) :
    ∃ u v : ℝ, 0 < v ∧ v < u ∧ u^2+v^2=1 ∧ z ≤ 2*u*v := by
  let u := √(1/(1+z^2))
  have hp : 0 < u := by unfold u; positivity
  have hsq : u^2 = 1/(1+z^2) := Real.sq_sqrt (by positivity)
  have he : u^2+(z*u)^2 = 1 := by
    rw [mul_pow,hsq]
    field_simp
  have hhh : z*u < u := mul_lt_of_lt_one_left hp hl
  refine ⟨u,z*u,mul_pos hz hp,hhh,he,?_⟩
  have hle : 1 ≤ 2*u^2 := by nlinarith [show 0 < z*u by positivity]
  nlinarith [mul_le_mul_of_nonneg_left hle hz.le]

theorem mean_output_states (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    ∀ i : Fin 2, IsQuantumState
      (binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5)) i) := by
  obtain ⟨_,_,ha,hb,_⟩ := mean_path_loss hv hu e
  intro i
  fin_cases i
  · exact ⟨ha.1.posSemidef,ha.2⟩
  · exact ⟨hb.1.posSemidef,hb.2⟩

theorem mean_input_states : ∀ i : Fin 2, IsQuantumState (binaryRows criticalA criticalB i) := by
  intro i
  fin_cases i
  · exact criticalA_state
  · exact criticalB_state

theorem mean_forward_bound (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    let X := binaryRows criticalA criticalB
    let Y := binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5))
    (∀ n, plainBlocks X Y n n) ∧ (1:ℝ) ∈ upperBounds (blockSlopes (overlapBlocks X Y)) := by
  intro X Y
  obtain ⟨_,_,a,b,_,_,h,_,he,_⟩ := mean_path_loss hv hu e
  refine ⟨fun n => exact_power h n,?_⟩
  have bound := mean_power_slopes (F := overlapBlocks X Y)
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (0:ℝ)<4/5) (by norm_num) (by
      intro n m g
      have q := overlap_profile_order_all criticalA_state criticalB_state
        ⟨a.1.posSemidef,a.2⟩ ⟨b.1.posSemidef,b.2⟩ g (1/2) (by constructor <;> norm_num)
      rwa [← he (1/2) (by constructor <;> norm_num),critical_half] at q)
  rwa [div_self (Real.log_neg (by norm_num : (0:ℝ)<4/5) (by norm_num)).ne] at bound

theorem mean_reverse_small {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℝ, 0 < v ∧ v < u ∧ u^2+v^2=1 ∧
      ε ∈ upperBounds (blockSlopes (overlapBlocks
        (binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5)))
        (binaryRows criticalA criticalB))) := by
  have hb : (0:ℝ) < 4/5 := by norm_num
  have hb' : (4/5:ℝ) < 1 := by norm_num
  obtain ⟨u,v,hv,hu,e,hz⟩ := mean_close_columns (Real.rpow_pos_of_pos hb ε)
    (Real.rpow_lt_one hb.le hb' hε)
  refine ⟨u,v,hv,hu,e,?_⟩
  have g := overlap_fidelity_slopes (mean_output_states hv hu e) mean_input_states
    (Real.rpow_pos_of_pos hb ε) (hz.trans (mean_overlap_lower hv hu e))
    mean_fid_critical.le hb hb'
  rwa [Real.log_rpow hb,mul_div_cancel_right₀ _ (Real.log_neg hb hb').ne] at g

end QuantumCommon
