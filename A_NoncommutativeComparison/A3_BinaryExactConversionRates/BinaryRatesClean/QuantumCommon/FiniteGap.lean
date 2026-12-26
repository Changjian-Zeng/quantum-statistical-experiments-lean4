import Main
import QuantumCommon.Operational
import QuantumCommon.BinaryPTP
import QuantumCommon.WordPower

/-! A uniform bound from the common positive substate, on both conventions
for the tensor index. The inequality uses only positivity and trace. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def gapSource := binaryRows leftR leftS
def gapTarget := binaryRows rightR rightS

def positiveBlocks {I J τ : Type} [Fintype I] [Fintype J]
    (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  PositiveExact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m)

theorem exactOK_iff_positive (n m : ℕ) :
    exactOK n m ↔ positiveBlocks gapSource gapTarget n m := by
  unfold positiveBlocks
  rw [← word_positive_iff, ← cert_ptp_rows_iff]
  constructor
  · rintro ⟨T, ht, h₀, h₁⟩
    refine ⟨T,ht,fun i => ?_⟩
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro ⟨T, ht, h⟩
    exact ⟨T,ht,h 0,h 1⟩

theorem gap_stable : BlockStable (plainBlocks gapSource gapTarget) := by
  apply plain_stable
  · intro i
    fin_cases i
    · exact leftR_valid.2
    · exact leftS_valid.2
  · intro i
    fin_cases i
    · exact rightR_valid.2
    · exact rightS_valid.2

theorem positive_mass {n m : ℕ} (h : positiveBlocks gapSource gapTarget n m) :
    ((65025:ℝ)/65536)^n ≤ ((1:ℝ)/8)^m := by
  obtain ⟨T,ht,hr,hs⟩ := (exactOK_iff_positive n m).mpr h
  have w := common_tpow_trace ht hr hs rightR_valid.1 rightC_psd rightC_mean
    sharedM_psd leftR_ge leftS_ge
  rw [sharedM_trace] at w
  exact w.trans (pow_le_pow_left₀
    (Complex.nonneg_iff.mp rightC_psd.trace_nonneg).1 rightC_trace m)

def massSlope : ℝ := Real.log (65025 / 65536) / Real.log (1 / 8)

theorem massSlope_pos : 0 < massSlope :=
  div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num))
    (Real.log_neg (by norm_num) (by norm_num))

theorem massSlope_strict : massSlope < 1 / 265 := by
  have hu : (1:ℝ)/8 < (65025/65536 : ℝ)^265 := by
    rw [show (265:ℕ) = 128+137 by decide, pow_add]
    norm_num
  have hl := Real.log_lt_log (by norm_num) hu
  rw [Real.log_pow] at hl
  unfold massSlope
  apply (div_lt_iff_of_neg (Real.log_neg (by norm_num) (by norm_num))).mpr
  norm_num at hl
  linarith

theorem positive_output_bound {n m : ℕ}
    (h : positiveBlocks gapSource gapTarget n m) : (m:ℝ) ≤ massSlope * n := by
  have hl := Real.log_le_log (by positivity) (positive_mass h)
  rw [Real.log_pow, Real.log_pow] at hl
  unfold massSlope
  rw [div_mul_eq_mul_div]
  exact (le_div_iff_of_neg (Real.log_neg (by norm_num) (by norm_num))).mpr
    (by rw [mul_comm (Real.log _)]; exact hl)

theorem gap_finite {n m : ℕ} (hn : 0 < n)
    (h : plainBlocks gapSource gapTarget n m) :
    265 * m < n ∧ (m:ℝ) / n ≤ massSlope := by
  have hp : positiveBlocks gapSource gapTarget n m := exact_positive h
  exact ⟨exact_finite hn ((exactOK_iff_positive _ _).mpr hp),
    (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (positive_output_bound hp)⟩

theorem gap_upper :
    massSlope ∈ upperBounds (blockSlopes (plainBlocks gapSource gapTarget)) := by
  rintro _ ⟨n, m, hn, h, rfl⟩
  exact (gap_finite hn h).2

theorem gap_floor_upper {r : ℝ} (h : EventuallyFloor (plainBlocks gapSource gapTarget) r) :
    r ≤ massSlope := eventual_le_block_bound gap_upper h

end QuantumCommon
