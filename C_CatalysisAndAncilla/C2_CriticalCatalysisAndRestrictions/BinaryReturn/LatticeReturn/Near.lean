import LatticeReturn.Kernel
import LatticeReturn.FarLimits
import AuxiliaryRadius
noncomputable section
namespace LatticeReturn
open Real Filter Topology AuxiliaryRadius
set_option maxHeartbeats 1200000
variable {C D : Step} {N : ℕ → ℕ} {a j L : ℕ → ℤ} {r x : ℝ}

theorem sqrt_shift (hn : Tendsto N atTop atTop) (d : ℕ) :
    Tendsto (fun n => √((N n-d:ℕ):ℝ) / √(N n:ℝ)) atTop (𝓝 1) := by
  simpa only [sqrt_div (Nat.cast_nonneg _), sqrt_one] using (Far.ratio_diff hn d).sqrt

theorem scaled_shift (hn : Tendsto N atTop atTop) (d : ℕ)
    (ha : Tendsto (fun n => (a n:ℝ)/√(N n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (a n:ℝ)/√((N n-d:ℕ):ℝ)) atTop (𝓝 x) := by
  have h := ha.div (sqrt_shift hn d) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [(Far.real_top hn).eventually (eventually_gt_atTop 0)] with n h
  exact div_div_div_cancel_right₀ (sqrt_pos.mpr h).ne' _ _

theorem rounded_limit (hn : Tendsto N atTop atTop) (r : ℝ) :
    Tendsto (fun n => (nearest (r*√(N n:ℝ)):ℝ)/√(N n:ℝ)) atTop (𝓝 r) := by
  have top : Tendsto (fun n => √(N n:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp (Far.real_top hn)
  have a : Tendsto (fun n => (1/2:ℝ)/√(N n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  have u := tendsto_const_nhds (x:=r) (f:=(atTop : Filter ℕ))
  have p := u.sub a
  have q := u.add a
  rw [sub_zero] at p
  rw [add_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' p q
  · filter_upwards [top.eventually (eventually_gt_atTop 0)] with n hp
    have z := (abs_le.mp (nearest_error (r*√(N n:ℝ)))).1
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
    linarith
  · filter_upwards [top.eventually (eventually_gt_atTop 0)] with n hp
    have z := (abs_le.mp (nearest_error (r*√(N n:ℝ)))).2
    rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hp]
    linarith

theorem Step.center_limit (E : Step) (lc : E.LocalLimit) (bd : E.LocalBound)
    (hn : Tendsto N atTop atTop) (hj : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop (𝓝 x))
    (hl : Tendsto (fun n => (L n:ℝ)/√(N n:ℝ)) atTop (𝓝 r)) :
    Tendsto (fun n => √(N n:ℝ) * E.S (N n) (L n) (j n)) atTop
      (𝓝 (kernelConst * (curve (E.variance 0) (x-r) + curve (E.variance 0) (x-(-r))))) := by
  have p := E.kernel_limit lc bd N (fun _ => 0) (fun n => j n - L n) (x-r) hn
    tendsto_const_nhds (by simpa only [mu_zero,mul_zero,sub_zero,Int.cast_sub,sub_div] using hj.sub hl)
  have q := E.kernel_limit lc bd N (fun _ => 0) (fun n => j n + L n) (x+r) hn
    tendsto_const_nhds (by simpa only [mu_zero,mul_zero,sub_zero,Int.cast_add,add_div] using hj.add hl)
  simpa only [zero_mul,G_zero,mul_zero,sub_zero,exp_zero,mul_one,S,mul_add,sub_neg_eq_add] using p.add q

theorem center_comparison {B : ℝ} (lc : C.LocalLimit) (bc : C.LocalBound)
    (ld : D.LocalLimit) (bd : D.LocalBound)
    (d : ℕ) (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop (𝓝 x))
    (hl : Tendsto (fun n => (L n:ℝ)/√(N n:ℝ)) atTop (𝓝 r))
    (cmp : Comparison (C.variance 0) (D.variance 0) r B) :
    ∀ᶠ n in atTop, C.S (N n) (L n) (j n) ≤ exp B * D.S (N n-d) (L n) (j n) := by
  have f := (sqrt_shift hn d).mul (C.center_limit lc bc hn hj hl)
  rw [one_mul] at f
  have hm : Tendsto (fun n => N n - d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have g := (D.center_limit ld bd hm (scaled_shift hn d hj) (scaled_shift hn d hl)).const_mul (exp B)
  have less := f.eventually_lt g (by
    rw [mul_left_comm (exp B)]
    exact mul_lt_mul_of_pos_left (cmp x) kernel_pos)
  filter_upwards [less,(Far.real_top hn).eventually (eventually_gt_atTop 0),
    (Far.real_top hm).eventually (eventually_gt_atTop 0)] with n h p q
  rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr p).ne',mul_left_comm (exp B)] at h
  exact (lt_of_mul_lt_mul_left h (sqrt_nonneg _)).le

theorem middle_comparison {B : ℝ} (lc : C.LocalLimit) (bc : C.LocalBound)
    (ld : D.LocalLimit) (bd : D.LocalBound)
    (d : ℕ) (hn : Tendsto N atTop atTop)
    (gap : ∃ t u : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (N n:ℝ) * C.mu (t n) = a n) ∧
      (∀ᶠ n in atTop, ((N n-d:ℕ):ℝ) * D.mu (u n) = a n) ∧
      Tendsto (fun n => (t n * a n - (N n:ℝ) * C.G (t n)) -
        (u n * a n - ((N n-d:ℕ):ℝ) * D.G (u n))) atTop atTop) :
    ∀ᶠ n in atTop, C.W (N n) (a n) ≤ exp B * D.W (N n-d) (a n) := by
  obtain ⟨t,u,ht,hu,he,hf,hg⟩ := gap
  have hm : Tendsto (fun n => N n-d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have f := C.kernel_limit lc bc N t a 0 hn ht (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with n en
    rw [en,sub_self,zero_div])
  have g := D.kernel_limit ld bd (fun n => N n-d) u a 0 hm hu (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf] with n en
    rw [en,sub_self,zero_div])
  have f' := ((sqrt_shift hn d).mul f).div_atTop (tendsto_exp_atTop.comp hg)
  have g' := g.const_mul (exp B)
  have p := f'.eventually_lt g' (mul_pos (exp_pos _) (mul_pos kernel_pos (exp_pos _)))
  filter_upwards [p,(Far.real_top hn).eventually (eventually_gt_atTop 0),
    (Far.real_top hm).eventually (eventually_gt_atTop 0)] with n h hn' hm'
  simp only [Function.comp_apply,exp_sub] at h
  have e := (sqrt_pos.mpr hn').ne'
  have m := sqrt_pos.mpr hm'
  apply le_of_lt
  field_simp at h
  exact h

end LatticeReturn
