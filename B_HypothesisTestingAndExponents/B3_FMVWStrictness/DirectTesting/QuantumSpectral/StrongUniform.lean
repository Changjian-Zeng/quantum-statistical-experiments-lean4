import QuantumSpectral.StrongMoving
import QuantumSpectral.StrongSample
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology

variable {F : ℕ → Set (Space m)} {a d : ℕ}

theorem sample_rate (hs : StateFamily S) (ht : StateFamily T) (ha : 0 < a)
    (hf : ∀ n, TestSample T (F n) n (a*(n+1)^d)) (r : ℝ) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess S (F n) n r) / n) atTop
      (𝓝 (strongRate S T r)) := by
  have full := rate_tendsto hs ht r
  have lin := (tendsto_const_nhds (x := Real.log (a:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have low := full.sub (lin.add (polynomial_log_limit d))
  rw [zero_add,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low full (fun n => ?_) (fun n => ?_)
  · have z := (hf n).best hs ht (by positivity) r
    have lb : StateFamily (F n) := ⟨(hf n).2.1, fun Y hy => ht.2 Y ((hf n).1 hy)⟩
    have lg := Real.log_le_log (best_bounds hs lb n r).1 z
    rw [Nat.cast_mul,Real.log_mul (by positivity) (best_bounds hs ht n r).1.ne',
      Real.log_mul (by positivity) (by positivity)] at lg
    change -Real.log (bestSuccess S T n r) / n -
      (Real.log (a:ℝ) / n + Real.log (((n+1)^d : ℕ):ℝ) / n) ≤ _
    rw [← add_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact div_le_div_of_nonneg_right (neg_le_neg
      (Real.log_le_log (best_bounds hs ht n r).1
        (best_restrict hs ht hs (Subset.refl S) (hf n).1 n le_rfl))) (by positivity)

/-- The selected labels work simultaneously at all real thresholds. -/
theorem sample_error {U : Set (Space m)} (hs : StateFamily S) (ht : StateFamily T)
    (hd : 0 < d) (hf : TestSample T U n d) (r : ℝ) :
    0 ≤ Real.log (bestSuccess S U n r) - Real.log (bestSuccess S T n r) ∧
    Real.log (bestSuccess S U n r) - Real.log (bestSuccess S T n r) ≤ Real.log d := by
  have hu : StateFamily U := ⟨hf.2.1, fun Y hy => ht.2 Y (hf.1 hy)⟩
  have low := Real.log_le_log (best_bounds hs ht n r).1
    (best_restrict hs ht hs (Subset.refl S) hf.1 n le_rfl)
  have high := Real.log_le_log (best_bounds hs hu n r).1 (hf.best hs ht hd r)
  rw [Real.log_mul (by positivity) (best_bounds hs ht n r).1.ne'] at high
  exact ⟨sub_nonneg.mpr low,sub_le_iff_le_add.mpr high⟩

end QuantumSpectral
