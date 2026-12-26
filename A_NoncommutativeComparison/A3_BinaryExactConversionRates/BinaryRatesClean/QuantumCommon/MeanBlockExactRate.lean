import QuantumCommon.MeanBlockExact

/-! A strict upper bound on every reverse block slope, including when
the nonorthogonal catalyst and its finite dimension vary by block. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {u v : ℝ}

theorem mean_output_slope_bound (hv : 0 < v) (hu : v < u) (he : u^2+v^2 = 1) :
    let X := binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5))
    let Y := binaryRows criticalA criticalB
    let R := Real.log (Real.sqrt (16/25 + 9/25*(2*u*v)^2)) / Real.log (4/5)
    R ∈ Set.Ioo (0:ℝ) 1 ∧
    R ∈ upperBounds (blockSlopes (overlapBlocks X Y)) ∧
    R ∈ upperBounds (eventualRates (overlapBlocks X Y)) := by
  intro X Y R
  let F := rootFidelity (meanOutput u v (4/5)) (meanOutput u v (1/5))
  have h : F ∈ Set.Ioo (4/5:ℝ) 1 := mean_output_fidelity_strict hv hu he
  have hr : R = Real.log F / Real.log (4/5) := by
    unfold R
    rw [← mean_output_fidelity hv hu he, Real.sqrt_sq (rootFidelity_nonneg _ _)]
  have hb : (0:ℝ) < 4/5 := by norm_num
  have hb' : (4/5:ℝ) < 1 := by norm_num
  have hf := hb.trans h.1
  have hn := Real.log_neg hb hb'
  have hx : ∀ i, IsQuantumState (X i) := by
    obtain ⟨_,_,ha,hb₁,_⟩ := mean_path_loss hv hu he
    intro i
    fin_cases i
    · exact ⟨ha.1.posSemidef,ha.2⟩
    · exact ⟨hb₁.1.posSemidef,hb₁.2⟩
  have hy : ∀ i, IsQuantumState (Y i) := by
    intro i
    fin_cases i
    · exact criticalA_state
    · exact criticalB_state
  rw [hr]
  refine ⟨⟨div_pos_of_neg_of_neg (Real.log_neg hf h.2) hn,?_⟩,
    overlap_fidelity_slopes hx hy hf le_rfl mean_fid_critical.le hb hb',?_⟩
  · rw [div_lt_iff_of_neg hn,one_mul]
    exact Real.log_lt_log hb h.1
  · exact fun _ ht => overlap_fidelity_rate hx hy hf le_rfl mean_fid_critical.le hb hb' ht

end QuantumCommon