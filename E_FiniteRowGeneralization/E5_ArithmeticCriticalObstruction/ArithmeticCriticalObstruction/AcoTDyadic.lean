import Mathlib

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def rootApprox (m : ℕ) : ℚ := (Nat.sqrt (2 * 2^m * 2^m) : ℚ) / (2:ℚ)^m

scoped notation "signalReal" => (fun s : ℕ => (1/2:ℝ) + Real.sqrt 2 / 2^(s+5))

def signalApprox (s m : ℕ) : ℚ := 1/2 + rootApprox m / 2^(s+5)

theorem root_approx_bounds (m : ℕ) :
    0 ≤ Real.sqrt 2 - (rootApprox m:ℝ) ∧ Real.sqrt 2 - (rootApprox m:ℝ) ≤ (1/2:ℝ)^m := by
  let n := 2 * 2^m * 2^m
  let w := Real.sqrt 2 * 2^m
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w*w = (n:ℝ) := by
    unfold w n
    push_cast
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (by norm_num)]
    ring
  have hu : (n.sqrt:ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hv : (n:ℝ) < (n.sqrt+1:ℝ) * (n.sqrt+1:ℝ) := by exact_mod_cast Nat.lt_succ_sqrt n
  have ha : (n.sqrt:ℝ) ≤ w := by nlinarith
  have hb : w ≤ (n.sqrt+1:ℝ) := by nlinarith
  have he : (rootApprox m:ℝ) = (n.sqrt:ℝ)/(2:ℝ)^m := by
    unfold rootApprox n
    push_cast
    rfl
  rw [he,div_pow,one_pow]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ha)
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
  simpa only [add_comm] using hb

theorem root_two_upper : Real.sqrt 2 ≤ 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem signal_tail {s m : ℕ} (h : m ≤ s) :
    |signalReal s - 1/2| ≤ (1/2:ℝ)^m := by
  simp only [add_sub_cancel_left,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ Real.sqrt 2 / 2^(s+5)),div_pow,one_pow]
  have he : (2:ℝ)^m ≤ 2^s := pow_le_pow_right₀ (by norm_num) h
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  nlinarith [show 0 ≤ (2:ℝ)^s by positivity,
    mul_le_mul_of_nonneg_right root_two_upper (by positivity : (0:ℝ) ≤ 2^m)]

theorem signal_mem (s : ℕ) : signalReal s ∈ Icc (1/3:ℝ) (2/3) := by
  have hd : (2:ℝ)^5 ≤ 2^(s+5) := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : Real.sqrt 2 / 2^(s+5) ≤ (2:ℝ)/32 :=
    div_le_div₀ (by norm_num) root_two_upper (by norm_num) (by norm_num at hd; exact hd)
  constructor
  · linarith [show 0 ≤ Real.sqrt 2 / (2:ℝ)^(s+5) by positivity]
  linarith

theorem signal_irrat (s : ℕ) : Irrational (signalReal s) := by
  have h := (irrational_sqrt_two.div_ratCast (q := (2:ℚ)^(s+5)) (by positivity)).ratCast_add (1/2)
  push_cast at h
  exact h

theorem signal_close (s m : ℕ) :
    |signalReal s - (signalApprox s m:ℝ)| ≤ (1/2:ℝ)^m := by
  obtain ⟨ha,hb⟩ := root_approx_bounds m
  unfold signalApprox
  push_cast
  rw [add_sub_add_left_eq_sub,←sub_div,abs_of_nonneg (div_nonneg ha (by positivity))]
  exact (div_le_self ha (one_le_pow₀ (by norm_num))).trans hb

end ArithmeticCriticalObstruction

