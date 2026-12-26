import QuantumSpectral.PositiveValue
import QuantumSpectral.StrongLimit

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology

theorem rate_tendsto (hs : StateFamily S) (ht : PositiveFamily T) (r : ℝ) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess S T n r) / n) atTop (𝓝 (strongRate S T r)) := by
  apply strong_limit (fun n => best_bounds hs ht n r)
  exact fun i j => best_join hs ht i j (by push_cast; ring)

theorem rate_mono (hs : StateFamily S) (ht : PositiveFamily T)
    {U V : Set (Space m)} (hu : StateFamily U) (hv : PositiveFamily V) {r s : ℝ}
    (h : ∀ n, bestSuccess S T n r ≤ bestSuccess U V n s) :
    strongRate U V s ≤ strongRate S T r := by
  apply le_of_tendsto_of_tendsto' (rate_tendsto hu hv s) (rate_tendsto hs ht r)
  exact fun n => div_le_div_of_nonneg_right (neg_le_neg
    (Real.log_le_log (best_bounds hs ht n r).1 (h n))) (by positivity)

theorem rate_shift (hs : StateFamily S) (ht : PositiveFamily T) {r s : ℝ} (h : r ≤ s) :
    strongRate S T r ≤ strongRate S T s ∧ strongRate S T s ≤ strongRate S T r + (s-r) := by
  refine ⟨rate_mono hs ht hs ht (fun n => best_restrict hs ht hs
    (Subset.refl S) (Subset.refl T) n h),?_⟩
  apply le_of_tendsto_of_tendsto (rate_tendsto hs ht s)
    ((rate_tendsto hs ht r).add (tendsto_const_nhds (x := s-r)))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have b := (best_bounds hs ht n r).1
  have c := Real.log_le_log (mul_pos (Real.exp_pos _) b) (best_shift hs ht n h)
  rw [Real.log_mul (Real.exp_pos _).ne' b.ne', Real.log_exp] at c
  change -Real.log (bestSuccess S T n s) / n ≤ -Real.log (bestSuccess S T n r) / n + (s-r)
  rw [div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
  linarith

theorem rate_nonneg (hs : StateFamily S) (ht : PositiveFamily T) (r : ℝ) :
    0 ≤ strongRate S T r := by
  apply ge_of_tendsto' (rate_tendsto hs ht r)
  intro n
  have b := best_bounds hs ht n r
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos b.1.le b.2)) (by positivity)

theorem rate_block (hs : StateFamily S) (ht : PositiveFamily T) {n : ℕ} (hn : 0 < n) (r : ℝ) :
    strongRate S T r ≤ -Real.log (bestSuccess S T n r) / n := by
  apply csInf_le _ (show -Real.log (bestSuccess S T n r) / n ∈
    {a | ∃ k : ℕ, 0 < k ∧ -Real.log (bestSuccess S T k r) / k = a} from ⟨n,hn,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨k,_,rfl⟩
  have b := best_bounds hs ht k r
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos b.1.le b.2)) (by positivity)

end QuantumSpectral.Positive
