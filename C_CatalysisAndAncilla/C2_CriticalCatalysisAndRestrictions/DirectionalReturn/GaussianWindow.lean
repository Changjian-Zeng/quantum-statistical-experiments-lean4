import LatticeReturn.Near
import LatticeReturn.LocalLimit

noncomputable section
namespace GaussianCuts
open Real Filter Topology LatticeReturn AuxiliaryRadius Set
set_option maxHeartbeats 1300000

variable {C D : Step} {s B A x : ℝ} {N : ℕ → ℕ} {j : ℕ → ℤ}

theorem density_gap {u v : ℝ} (hu : 0 < u) (hv : u < v)
    (hs : 0 ≤ s) (hsA : s < A) (hl : B ≤ exponent u v A) (hx : |x| ≤ s) :
    exp B * curve v x < curve u x := by
  have hsq : x^2 < A^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have gap := mul_lt_mul_of_pos_left hsq (sub_pos.mpr (one_div_lt_one_div_of_lt hu hv))
  rw [curve,curve,← exp_add,exp_lt_exp]
  unfold exponent at hl
  linear_combination hl + gap / 2

theorem center_limit (E : Step) (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => √(N n:ℝ) * E.mass 0 (N n) (j n)) atTop
        (𝓝 (curve (E.variance 0) x / √(2*π))) := by
  have h := E.local_limit N (fun _ => 0) j 0 x hn tendsto_const_nhds
    (by simpa only [Step.mu_zero,mul_zero,sub_zero] using hj)
  have hv := E.variance_pos 0
  have eq : exp (log (E.variance 0) / 2) = √(E.variance 0) := by
    rw [← Real.log_sqrt hv.le,exp_log (sqrt_pos.mpr hv)]
  rw [curve,sub_eq_add_neg,exp_add,neg_div,exp_neg,eq]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π),neg_div] at h
  convert h using 2
  ring

theorem strict_center (hv : C.variance 0 < D.variance 0) (d : ℕ)
    (hs : 0 ≤ s) (hsA : s < A) (hl : B ≤ exponent (C.variance 0) (D.variance 0) A)
    (hx : |x| ≤ s) (hn : Tendsto N atTop atTop)
    (hj : Tendsto (fun n => (j n:ℝ)/√(N n:ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, exp B * D.mass 0 (N n-d) (j n) + (N n:ℝ)⁻¹ <
      C.mass 0 (N n) (j n) := by
  have hm : Tendsto (fun n => N n-d) atTop atTop := (tendsto_sub_atTop_nat d).comp hn
  have f := center_limit C hn hj
  have g := center_limit D hm (scaled_shift hn d hj)
  have top := tendsto_sqrt_atTop.comp (Far.real_top hn)
  have h := ((g.div (sqrt_shift hn d) one_ne_zero).const_mul (exp B)).add top.inv_tendsto_atTop
  rw [div_one,add_zero,← mul_div_assoc] at h
  have small := h.eventually_lt f (div_lt_div_of_pos_right
    (density_gap (C.variance_pos 0) hv hs hsA hl hx) (by positivity))
  filter_upwards [small,(Far.real_top hn).eventually (eventually_gt_atTop 0),
    (Far.real_top hm).eventually (eventually_gt_atTop 0)] with n z p q
  have a := sqrt_pos.mpr p
  have c := sqrt_pos.mpr q
  have id : √(N n:ℝ) * (N n:ℝ)⁻¹ = (√(N n:ℝ))⁻¹ := by
    field_simp
    nlinarith [sq_sqrt p.le]
  apply lt_of_mul_lt_mul_left _ a.le
  rw [mul_add,id]
  simp only [Pi.div_apply,Pi.inv_apply,Function.comp_apply] at z
  convert z using 2 <;> field_simp

theorem uniform_gap (hv : C.variance 0 < D.variance 0) (d : ℕ)
    (hs : 0 ≤ s) (hsA : s < A) (hl : B ≤ exponent (C.variance 0) (D.variance 0) A) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, |(a:ℝ)| ≤ s*√(n:ℝ) →
      exp B * D.mass 0 (n-d) a + (n:ℝ)⁻¹ < C.mass 0 n a := by
  by_contra bad
  rw [not_eventually,frequently_atTop] at bad
  push Not at bad
  choose M hm a ha hbad using bad
  have hn : Tendsto M atTop atTop := tendsto_atTop_mono hm tendsto_id
  have t : ∀ᶠ n in atTop, (a n:ℝ)/√(M n:ℝ) ∈ Icc (-s) s := by
    filter_upwards [(Far.real_top hn).eventually (eventually_gt_atTop 0)] with n p
    apply abs_le.mp
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_iff₀ (sqrt_pos.mpr p)).mpr (ha n)
  obtain ⟨y,hy,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq' t.frequently
  obtain ⟨i,hi⟩ := (strict_center (N:=M ∘ φ) (j:=a ∘ φ) hv d hs hsA hl
    (abs_le.mpr hy) (hn.comp hφ.tendsto_atTop) lim).exists
  exact (hbad (φ i)).not_gt hi

end GaussianCuts
