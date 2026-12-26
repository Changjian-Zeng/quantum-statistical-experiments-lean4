import SymmetricReturn.Core

noncomputable section
namespace SymmetricReturn
open LatticeReturn AuxiliaryRadius FlagCriteria.Radius Real Filter Topology
set_option maxHeartbeats 1200000

variable {m : ℕ} {C D : Step} {N : ℕ → ℕ} {j : ℕ → ℤ} {x : ℝ}

theorem window_limit (P : Profile m) (E : Step) (d : ℕ)
    (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => √((N n-d:ℕ):ℝ) * P.sumAt E (N n) (N n-d) (j n)) atTop
      (𝓝 (kernelConst * P.mix (E.variance 0) x)) := by
  have hm : Tendsto (fun n => N n-d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  simp only [Profile.sumAt, Profile.mix, Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  have hs : Tendsto (fun n => ((j n - P.shift (N n) i:ℤ):ℝ)/√(N n:ℝ))
      atTop (𝓝 (x - P.y i)) := by
    simpa only [Profile.shift, Int.cast_sub, sub_div] using hj.sub (rounded_limit hn (P.y i))
  have h := E.kernel_limit E.local_limit E.local_bound (fun n => N n-d) (fun _ => 0)
    (fun n => j n - P.shift (N n) i) (x-P.y i) hm tendsto_const_nhds
    (by simpa only [Step.mu_zero,mul_zero,sub_zero] using
      scaled_shift (a:=fun n => j n - P.shift (N n) i) hn d hs)
  simpa only [zero_mul,Step.G_zero,mul_zero,sub_zero,exp_zero,mul_one,mul_left_comm (P.p i)]
    using h.const_mul (P.p i)

theorem window_center {B : ℝ} (P : Profile m) (d : ℕ)
    (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop (𝓝 x))
    (cmp : P.strict (C.variance 0) (D.variance 0) B) :
    ∀ᶠ n in atTop, P.sumAt C (N n) (N n) (j n) ≤ exp B * P.sumAt D (N n) (N n-d) (j n) := by
  have f := (sqrt_shift hn d).mul (window_limit P C 0 hn hj)
  simp only [Nat.sub_zero, one_mul] at f
  have hm : Tendsto (fun n => N n-d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have g := (window_limit P D d hn hj).const_mul (exp B)
  have less := f.eventually_lt g (by
    rw [mul_left_comm (exp B)]
    exact mul_lt_mul_of_pos_left (cmp x) kernel_pos)
  filter_upwards [less,(Far.real_top hn).eventually (eventually_gt_atTop 0),
    (Far.real_top hm).eventually (eventually_gt_atTop 0)] with n h p q
  rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr p).ne',mul_left_comm (exp B)] at h
  exact (lt_of_mul_lt_mul_left h (sqrt_nonneg _)).le

end SymmetricReturn
