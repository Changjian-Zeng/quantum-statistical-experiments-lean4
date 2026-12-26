import QuantumCommon.FcFaceBlock

noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1800000

variable {D : ℕ} {L K : ℝ}

theorem fcFace_size_aux (hL : 0 ≤ L) (hD : 2 ≤ D) :
    (winPolyLength L (exp (L / D / 2)) : ℝ) ≤ 2 + 18 * exp 1 * L * D := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hd' := zero_lt_one.trans_le hd
  have ht : L / D / 2 ≤ L := by
    linarith [div_le_self hL hd]
  let b := 18 * exp 1 * L * D
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : 3*L ≤ b := by
    have he : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    calc
      _ ≤ 18 * 1 * L * 1 := by linarith
      _ ≤ b := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) hL) hd (by norm_num) (by positivity)
  have h₁ : 2*L + L / D / 2 ≤ b := by linarith
  have h₂ : (2*L + L / D / 2)^2 * exp 1 / (L / D / 2) ≤ b := by
    rcases hL.eq_or_lt with hh | hh
    · rw [← hh]
      simpa using hb
    apply (div_le_iff₀ (by positivity : 0 < L / D / 2)).mpr
    calc
      _ ≤ (3*L)^2 * exp 1 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (exp_pos _).le
      _ = b * (L / D / 2) := by unfold b; field_simp; ring
  have hc (z : ℝ) (hz : 0 ≤ z) (h : z ≤ b) : (⌈z⌉₊ : ℝ) ≤ 2+b := by
    linarith [Nat.ceil_lt_add_one hz]
  unfold winPolyLength
  rw [log_exp,Nat.cast_max,Nat.cast_max,Nat.cast_ofNat]
  exact max_le (le_add_of_nonneg_right hb) (max_le (hc _ (by positivity) h₁) (hc _ (by positivity) h₂))

/-- The extra dependence on the block length enters through a logarithm. -/
theorem fcFaceBlockNet_card (hK : 0 ≤ K) (k : ℕ) (hD : 2 ≤ D) :
    (fcFaceBlockNet K k D).card ≤
      2 * (⌈(D:ℝ) * log (2 + 18 * exp 1 * (k*K) * D)⌉₊ + 1) := by
  let L := k*K
  have hL : 0 ≤ L := by unfold L; positivity
  let N := winPolyLength L (exp (L / D / 2))
  have hN : 0 < (N:ℝ) := by
    have h : 2 ≤ N := le_max_left _ _
    exact Nat.cast_pos.mpr (by omega)
  have he := Real.log_le_log hN (fcFace_size_aux hL hD)
  refine (fcFaceNet_card (fcFaceRatio D) (fcFaceDepth (fcFaceRatio D) N)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.ceil_mono ?_) _))
  unfold fcFaceRatio
  push_cast
  rw [sub_sub_cancel,div_inv_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end QuantumCommon
