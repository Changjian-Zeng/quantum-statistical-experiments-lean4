import PowerTest

noncomputable section
namespace TargetForms
open Matrix QCert JointGrid CongruentForms PeakForms ExteriorPowers Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {L : Type}

theorem section_loss {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}
    (m : ∀ i, Compatible (M i)) (X Y : Packet L) [Nonempty X.D] [Nonempty Y.D]
    {z θ : ℝ} {s : ℂ} (ht : 0 < θ) (l : (exp z)^θ ≤ ‖s‖)
    (b : ∀ k : ℕ, 0 < k → ∃ i, ‖s^k‖^2 * topValue (M i) (2*θ) (symPacket Y k) ≤
      (2 * (Fintype.card (symPacket Y k).D : ℝ)) * topValue (M i) (2*θ) (symPacket X k))
    (t : ℝ) (a : t < z) :
    ∃ i, exp t * topValue (M i) 1 Y ≤ topValue (M i) 1 X := by
  have hq : 0 < 2*θ := by positivity
  have hp (i : I) (W : Packet L) := ((m i).pos W).posSemidef
  have nn (i : I) (W : Packet L) := top_nonneg (hp i) hq W
  have bound (k : ℕ) (hk : 0 < k) :
      ∃ i, (‖s‖^2)^k * topValue (M i) (2*θ) Y ^ k ≤
        (2 * ((k : ℝ)+1)^Fintype.card Y.D) * ((1:ℝ)^k * topValue (M i) (2*θ) X ^ k) := by
    obtain ⟨i,hi⟩ := b k hk
    rw [norm_pow, pow_right_comm, raised_top (m i) hq Y, raised_top (m i) hq X] at hi
    refine ⟨i, ?_⟩
    rw [one_pow, one_mul]
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sym_dim Y k) (by norm_num)) (pow_nonneg (nn i X) k))
  let u := (exp z)^(2*θ) / (exp t)^(2*θ)
  have pt := rpow_pos_of_pos (exp_pos t) (2*θ)
  have hu : 1 < u := (one_lt_div pt).mpr
    (rpow_lt_rpow (exp_pos t).le (exp_lt_exp.mpr a) hq)
  obtain ⟨i,hi⟩ := remove_dimension (sq_nonneg ‖s‖) zero_le_one
    (fun i => nn i X) (fun i => nn i Y) (Fintype.card Y.D) bound u hu
  rw [one_mul] at hi
  have e : u * (exp t)^(2*θ) ≤ ‖s‖^2 := by
    rw [show u * (exp t)^(2*θ) = (exp z)^(2*θ) from div_mul_cancel₀ _ pt.ne',
      two_mul, Real.rpow_add (exp_pos z), sq]
    exact mul_self_le_mul_self (rpow_pos_of_pos (exp_pos z) θ).le l
  have step : (exp t)^(2*θ) * topValue (M i) (2*θ) Y ≤ topValue (M i) (2*θ) X := by
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans hu)).mp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right e (nn i Y)).trans hi
  have nx := top_nonneg (hp i) one_pos X
  have ny := top_nonneg (hp i) one_pos Y
  refine ⟨i, (rpow_le_rpow_iff (mul_nonneg (exp_pos t).le ny) nx hq).mp ?_⟩
  rw [mul_rpow (exp_pos t).le ny, ← top_power (hp i) hq Y, ← top_power (hp i) hq X]
  exact step

end TargetForms
#print axioms TargetForms.section_loss
