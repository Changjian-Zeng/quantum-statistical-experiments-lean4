import QuantumCommon.Matched
import QuantumCommon.AnglePOVM
import QuantumCommon.AngleRotation
import QuantumCommon.BlockRate
import QuantumCommon.Examples

/-! Full integer yield and rates for the noncommuting pair of C02 §1. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

theorem angle_all_targets {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n m : ℕ) :
    Exact (angleSource n) (angleWords t m) ↔ (22/25:ℝ)^n ≤ t^m :=
  matched_erasure_iff angleInput angleFrame angle_factor
    (by rw [angle_inner]; norm_num) angle_measure (by norm_num) (by norm_num) ht ht' n m

/-- The same one-copy readout retains all the symmetric erasure tests. -/
theorem angle_sufficient_readout {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n m : ℕ) :
    Exact (angleSource n) (angleWords t m) ↔
      Exact (angleWords (22/25) n) (angleWords t m) :=
  (angle_all_targets ht ht' n m).trans
    (angle_post_iff (by norm_num) (by norm_num) ht ht' n m).symm

def angleBlocks (n m : ℕ) := Exact (angleSource n) (angleWords (2/5) m)

theorem angle_exact (n m : ℕ) : angleBlocks n m ↔ (22/25:ℝ)^n ≤ (2/5:ℝ)^m :=
  angle_all_targets (by norm_num) (by norm_num) n m

theorem angle_classical (n m : ℕ) :
    ViaMemory 1 (angleSource n) (angleWords (2/5) m) ↔ (22/25:ℝ)^n ≤ (2/5:ℝ)^m := by
  have hy : angleWords (2/5) m = fun i =>
      diagonal (fun w => (law (angleLaw (2/5) i) m w : ℂ)) := funext fun i => law_diag _ _
  refine Iff.trans ?_ (angle_exact n m)
  unfold angleBlocks
  rw [hy]
  exact classical_memory_one _ _

theorem angle_no_common_channel :
    ¬ Exact angleInput (fun i => diagLaw (angleLaw (2/5) i)) := by
  intro h
  have he := (angle_exact 1 1).mp (exact_power h 1)
  norm_num at he

theorem angle_first_output (n : ℕ) : angleBlocks n 1 ↔ 8 ≤ n := by
  rw [angle_exact]
  constructor
  · intro h
    by_contra! hn
    have hp : (22/25:ℝ)^7 ≤ (22/25:ℝ)^n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hu := hp.trans h
    norm_num at hu
  · intro h
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (by norm_num)

private theorem angle_mul (n m : ℕ) :
    angleBlocks n m ↔ (22/25:ℝ)^n * (5/2)^m ≤ 1 := by
  rw [angle_exact, show (5/2 : ℝ) = (2/5)⁻¹ by norm_num, inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]

theorem angle_yield (n m : ℕ) : angleBlocks n m ↔
    m ≤ ⌊(n:ℝ) * Real.log (25/22) / Real.log (5/2)⌋₊ := by
  simpa only [show (1:ℝ)/(22/25) = 25/22 by norm_num] using
    (angle_mul n m).trans (threshold_floor _ _ n m (by norm_num) (by norm_num) (by norm_num))

theorem angle_rate :
    IsLUB (blockSlopes angleBlocks) (Real.log (25/22) / Real.log (5/2)) := by
  simp only [blockSlopes, angle_mul]
  simpa only [show (1:ℝ)/(22/25) = 25/22 by norm_num] using
    threshold_sup (22/25) (5/2) (by norm_num) (by norm_num) (by norm_num)

theorem cutoff_eventual {F : ℕ → ℕ → Prop} {s r : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hr : 1 < r)
    (hf : ∀ n m, F n m ↔ s^n * r^m ≤ 1) (v : ℝ) :
    EventuallyFloor F v ↔ v ≤ Real.log (1/s) / Real.log r := by
  refine linear_eventual_iff
    (div_nonneg (Real.log_pos ((one_lt_div hs).mpr hs')).le (Real.log_pos hr).le) ?_ v
  intro n m
  rw [hf, threshold_linear _ _ _ _ hs hr, mul_comm (_ / _), ← mul_div_assoc]

theorem angle_eventual (v : ℝ) :
    EventuallyFloor angleBlocks v ↔ v ≤ Real.log (25/22) / Real.log (5/2) := by
  simpa only [show (1:ℝ)/(22/25) = 25/22 by norm_num] using
    cutoff_eventual (by norm_num) (by norm_num) (by norm_num) angle_mul v

theorem b02_eventual (v : ℝ) :
    EventuallyFloor (fun n m => Exact (twoRows bx bz n) (twoRows bp bq m)) v ↔ v ≤ 1/4 := by
  refine linear_eventual_iff (by norm_num) ?_ v
  intro n m
  rw [b02_exact]
  have h : 4*m ≤ n ↔ 4*(m:ℝ) ≤ n := by exact_mod_cast Iff.rfl
  rw [h]
  constructor <;> intro g <;> linarith

theorem c02_eventual (v : ℝ) :
    EventuallyFloor (fun n m => Exact (twoRows cx cz n) (twoRows cp cq m)) v ↔
      v ≤ Real.log (10/3) / Real.log (15/4) := by
  simpa only [show (1:ℝ)/(3/10) = 10/3 by norm_num] using
    cutoff_eventual (by norm_num) (by norm_num) (by norm_num) c02_exact v

end QuantumCommon
