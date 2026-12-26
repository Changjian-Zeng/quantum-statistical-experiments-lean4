import Mathlib

noncomputable section
namespace GaussianCuts
open Real Filter Topology
set_option maxHeartbeats 1200000

def Small (B : ℝ) (n : ℕ) (x : ℝ) := exp B * x < (n:ℝ)⁻¹

theorem small_exp (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Small B n (4 * exp (-c*√(n:ℝ))) := by
  have top : Tendsto (fun n : ℕ => c * √(n:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have small := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp top
  have hs := (small.const_mul (exp B * 4))
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (sq_pos_of_pos hc)),eventually_gt_atTop 0] with n h hn
  dsimp only [Function.comp_apply] at h
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← neg_mul] at h
  have p : (0:ℝ) < n := by exact_mod_cast hn
  unfold Small
  rw [← one_div,lt_div_iff₀ p]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  linear_combination h

theorem center_positive {b a l : ℝ} (h : 2*b < a) :
    ∀ᶠ n : ℕ in atTop, ∀ F M : ℝ, exp (-(b*√(n:ℝ))) ≤ F →
      exp (-l * (a*√(n:ℝ))) * (F - 2 * exp (-(a*√(n:ℝ))/2)) ≤ M →
      exp (-(b+l*a)*√(n:ℝ)) ≤ 2*M := by
  have top : Tendsto (fun n : ℕ => (a/2-b)*√(n:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  filter_upwards [(tendsto_exp_atTop.comp top).eventually (eventually_ge_atTop 4)] with n hn
  intro F M hf hm
  have h₁ : 4 * exp (-(a*√(n:ℝ))/2) ≤ exp (-(b*√(n:ℝ))) := by
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    dsimp only [Function.comp_apply] at hn
    convert hn using 2
    congr 1
    ring
  calc
    _ = exp (-l*(a*√(n:ℝ))) * exp (-(b*√(n:ℝ))) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (-l*(a*√(n:ℝ))) * (2*(F-2*exp (-(a*√(n:ℝ))/2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ ≤ 2*M := by linarith

def Shelf (a : ℝ) (n : ℕ) : ℤ := ⌈a*√(n:ℝ)⌉

theorem shelf_bounds {a s : ℝ} (ha : 0 ≤ a) (has : a < s) :
    ∀ᶠ n in atTop, 0 ≤ (Shelf a n:ℝ) ∧
      (Shelf a n:ℝ) ≤ ((a+s)/2)*√(n:ℝ) ∧ (Shelf a n:ℝ) ≤ s*√(n:ℝ) := by
  have top : Tendsto (fun n : ℕ => ((s-a)/2)*√(n:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  filter_upwards [top.eventually (eventually_ge_atTop 1)] with n hn
  unfold Shelf
  have le := Int.ceil_lt_add_one (a*√(n:ℝ))
  exact ⟨le_trans (by positivity) (Int.le_ceil _),by linarith,by linarith⟩

theorem decay {a b l s : ℝ} (B : ℝ) (hl : 0 < l) (has : a < s)
    (hab : b+l*a < a/2) :
    ∀ᶠ n : ℕ in atTop, ∀ t H : ℝ, s*√(n:ℝ) < t →
      (Shelf a n:ℝ) ≤ ((a+s)/2)*√(n:ℝ) →
      exp (-(b+l*a)*√(n:ℝ)) ≤ 2*H →
      exp B * (exp (-l*(t-(Shelf a n:ℝ))) * H + exp (-(Shelf a n:ℝ)/2)) <
        (n:ℝ)⁻¹ * H := by
  let c := l*((s-a)/2)
  let z := a/2-(b+l*a)
  have hc : 0 < c := mul_pos hl (half_pos (sub_pos.mpr has))
  have hz : 0 < z := sub_pos.mpr hab
  filter_upwards [small_exp B hc,small_exp B hz] with n hn h'
  intro t H ht hs hm
  have hp : 0 < H := by linarith [exp_pos (-(b+l*a)*√(n:ℝ))]
  have x : exp (-l*(t-(Shelf a n:ℝ))) ≤ exp (-c*√(n:ℝ)) := by
    rw [exp_le_exp]
    unfold c
    nlinarith [mul_le_mul_of_nonneg_left hs hl.le,mul_lt_mul_of_pos_left ht hl]
  have y : exp (-(Shelf a n:ℝ)/2) ≤ exp (-z*√(n:ℝ)) * (2*H) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    unfold z Shelf
    linarith [Int.le_ceil (a*√(n:ℝ))]
  have e := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right x hp.le) y) (exp_pos B).le
  unfold Small at hn h'
  linarith only [e,mul_lt_mul_of_pos_right hn hp,mul_lt_mul_of_pos_right h' hp,
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n)) hp.le]

end GaussianCuts
