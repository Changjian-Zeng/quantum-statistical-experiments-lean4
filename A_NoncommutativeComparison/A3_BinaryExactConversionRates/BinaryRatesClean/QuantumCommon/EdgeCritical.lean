import QuantumCommon.MaskCoinSides
import QuantumCommon.RootGeometry

/-! A commuting pair for which the profile is minimized in the interior.
The minimum is rational, despite the nontrivial likelihood ratios. -/
noncomputable section
namespace QuantumCommon
open QCert Real BlockDiagMemory

def criticalA : Sq (Fin 2) := bernState (4/5)
def criticalB : Sq (Fin 2) := bernState (1/5)

private theorem high_mem : (4/5:ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
private theorem low_mem : (1/5:ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

theorem criticalA_state : IsQuantumState criticalA := bern_state high_mem
theorem criticalB_state : IsQuantumState criticalB := bern_state low_mem

theorem critical_profile {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile criticalA criticalB s =
      4/5 * (exp (s * log 4))⁻¹ + 1/5 * exp (s * log 4) := by
  unfold criticalA criticalB
  rw [bern_profile high_mem low_mem hs,
    show (1-4/5:ℝ) = 1/5 by norm_num,show (1-1/5:ℝ) = 4/5 by norm_num]
  have h : 0 < (4/5:ℝ) ∧ 0 < (1/5:ℝ) := by constructor <;> norm_num
  simp only [edgeSeg,ite_eq_left h,ite_eq_left h.symm]
  rw [show 1/5 / (4/5:ℝ) = (4:ℝ)⁻¹ by norm_num,
    show 4/5 / (1/5:ℝ) = 4 by norm_num,log_inv,mul_neg,exp_neg]

theorem critical_zero : commonProfile criticalA criticalB 0 = 1 := by
  rw [critical_profile ⟨le_rfl,zero_le_one⟩]
  norm_num

theorem critical_one : commonProfile criticalA criticalB 1 = 1 := by
  rw [critical_profile ⟨zero_le_one,le_rfl⟩,one_mul,exp_log (by norm_num)]
  norm_num

theorem critical_reverse_zero : commonProfile criticalB criticalA 0 = 1 := by
  unfold criticalA criticalB
  rw [bern_profile low_mem high_mem ⟨le_rfl,zero_le_one⟩]
  norm_num [edgeSeg]

theorem critical_half : commonProfile criticalA criticalB (1/2) = 4/5 := by
  have he : exp (1/2 * log 4) = 2 := by
    have e : exp (1/2 * log 4) * exp (1/2 * log 4) = 4 := by
      rw [← exp_add,show 1/2 * log 4 + 1/2 * log 4 = log 4 by ring,exp_log (by norm_num)]
    nlinarith only [e,exp_pos (1/2 * log 4)]
  rw [critical_profile (by constructor <;> norm_num),he]
  norm_num

theorem critical_lower {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    4/5 ≤ commonProfile criticalA criticalB s := by
  rw [critical_profile hs]
  let t := exp (s*log 4)
  have ht : 0 < t := exp_pos _
  change 4/5 ≤ 4/5 * t⁻¹ + 1/5 * t
  field_simp
  nlinarith only [sq_nonneg (t-2)]

theorem critical_root : commonRoot criticalA criticalB = 4/5 := by
  apply (profile_min criticalA_state.1 criticalB_state.1).unique
  refine ⟨⟨1/2,by constructor <;> norm_num,critical_half⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact critical_lower hs

end QuantumCommon
