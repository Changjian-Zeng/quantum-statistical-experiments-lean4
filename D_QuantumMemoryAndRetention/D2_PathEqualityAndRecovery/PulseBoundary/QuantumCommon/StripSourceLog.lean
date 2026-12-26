import QuantumCommon.StripSourceKernel

noncomputable section
namespace QuantumCommon
open Real

private theorem strip_log_series {v : ℝ} (hv : |v| < 1) :
    HasSum (fun n : ℕ => (1/(2*(n:ℝ)+1))*v^(2*n+1)) ((log (1+v)-log (1-v))/2) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one hv).mul_left (1/2)
  convert h using 1
  · ext n
    ring
  ring

private theorem strip_log_coefficient (n : ℕ) (v : ℝ) :
    v^2*((1/(2*(n:ℝ)+1))*v^(2*n+1)) -
      (1/(2*((n+1:ℕ):ℝ)+1))*v^(2*(n+1)+1) =
      v^3*(stripCoefficient n*(v^2)^n) := by
  unfold stripCoefficient
  push_cast
  rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add v (2*n+1) 2,pow_succ v (2*n),← pow_mul v 2 n]
  field_simp
  ring

theorem strip_kernel_log {v : ℝ} (hv : |v| < 1) :
    (1-v^2)*(log (1+v)-log (1-v))/2 = v-v^3*stripKernel (v^2) := by
  have h := strip_log_series hv
  have h' := (hasSum_nat_add_iff' 1).mpr h
  let F (k : ℕ) := (1/(2*(k:ℝ)+1))*v^(2*k+1)
  have h₀ : (∑ k ∈ Finset.range 1, F k) = v := by simp [F]
  have hs := (h.mul_left (v^2)).sub h'
  change HasSum (fun n : ℕ => v^2 * F n - F (n+1)) _ at hs
  have hcoef : (fun n : ℕ => v^2 * F n - F (n+1)) =
      fun n => v^3 * (stripCoefficient n * (v^2)^n) := funext fun n => strip_log_coefficient n v
  rw [hcoef] at hs
  rw [strip_kernel_series,← tsum_mul_left,hs.tsum_eq]
  unfold F at h₀
  rw [h₀]
  ring

end QuantumCommon
