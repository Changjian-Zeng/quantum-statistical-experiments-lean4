import QuantumCommon.CrossCodec
import QuantumCommon.RootGeometry

namespace QuantumCommon
open QCert BlockDiagMemory Filter Real
open scoped ComplexOrder
set_option maxHeartbeats 1100000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
  {n m : ℕ} {x y t : ℝ}

theorem strict_edge_scaled (hx : 0 < x) (hy : 0 < y)
    (ha : IsQuantumState A) (hb : IsQuantumState B)
    (he : (n:ℝ) * log (x/y) = m*t)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, edgeSeg x y s ^ n < commonProfile A B s ^ m) :
    x^n < commonRoot A (tiltRow B t) ^ m := by
  obtain ⟨s,hs,hs'⟩ := (profile_scaled_min ha.1 hb.1 t).1
  rw [← hs',mul_pow]
  have h₁ := hg s hs
  rw [edgeSeg,ite_eq_left ⟨hx,hy⟩,mul_pow,← Real.exp_nat_mul] at h₁
  have rel : (n:ℝ) * (s * log (y/x)) = -((m:ℝ) * (s*t)) := by
    rw [show log (y/x) = -log (x/y) by rw [log_div hx.ne' hy.ne',log_div hy.ne' hx.ne']; ring, mul_neg, mul_neg, mul_left_comm (n:ℝ),he]
    ring
  rw [rel,exp_neg,← div_eq_mul_inv] at h₁
  rw [← Real.exp_nat_mul,mul_comm (exp _)]
  exact (div_lt_iff₀ (exp_pos _)).mp h₁

theorem strict_mass_eventually (hx : 0 < x)
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hm : 0 < m) (hr : x^n < commonRoot A B ^ m) :
    ∀ᶠ k : ℕ in atTop, x^(k*n) < maximalMass A B (k*m) := by
  have ht := root_mul_limit (psd_mass_nn ha hb) (psd_root_limit ha hb) hm
  filter_upwards [ht.eventually (lt_mem_nhds hr),eventually_gt_atTop 0] with k hk hk'
  have hk'' : (0:ℝ) < k := by exact_mod_cast hk'
  change x^n < (maximalMass A B (m*k)) ^ (1/(k:ℝ)) at hk
  rw [Nat.mul_comm k n, Nat.mul_comm k m, pow_mul]
  by_contra! h
  have le := Real.rpow_le_rpow (psd_mass_nn ha hb (m*k)) h (show (0:ℝ) ≤ 1/k by positivity)
  rw [← Real.rpow_natCast_mul (pow_pos hx n).le,mul_one_div,div_self hk''.ne',Real.rpow_one] at le
  exact hk.not_ge le

end QuantumCommon
