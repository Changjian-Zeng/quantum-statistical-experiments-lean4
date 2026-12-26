import QuantumCommon.EnergyWeight

/-! The multiplicity correction and the square root factor away from the endpoints. -/
noncomputable section
namespace QuantumCommon
open Real

def spinFraction (n b : ℕ) : ℝ := 1 - (b : ℝ) / ((n : ℝ)-b+1)

theorem spin_fraction {n b : ℕ} (hn : b ≤ n) :
    (n.choose b : ℝ) - (if b = 0 then 0 else (n.choose (b-1) : ℝ)) =
      (n.choose b : ℝ) * spinFraction n b := by
  unfold spinFraction
  cases b with
  | zero => simp
  | succ k =>
    have hk : k < n := hn
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_add, Nat.cast_one] at h
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.cast_succ]
    rw [mul_sub, mul_one, ← mul_div_assoc, h, show (n : ℝ) - (k+1) + 1 = n-k by ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr (by exact_mod_cast hk.ne'))]

theorem spin_fraction_range {δ : ℝ} {n b : ℕ} (hδ : 0 < δ) (hb : 0 < b) (hn : 2*b ≤ n)
    (hr : (b : ℝ)/n ≤ 1/2-δ) : δ ≤ spinFraction n b ∧ spinFraction n b ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hf := (div_le_iff₀ hn').mp hr
  have hd : 0 < (n : ℝ)-b+1 := by
    have hh : (b : ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
    linarith
  have hu : δ ≤ 1 := by linarith [(div_pos hb' hn').trans_le hr]
  unfold spinFraction
  refine ⟨(le_sub_comm).mpr ?_, sub_le_self _ (div_nonneg hb'.le hd.le)⟩
  rw [div_le_iff₀ hd]
  nlinarith only [hf, mul_nonneg hδ.le hn'.le, mul_nonneg hδ.le hb'.le, hu]

theorem spin_root_range {δ z : ℝ} (hδ : 0 < δ) (hl : δ ≤ z) (hr : z ≤ 1/2-δ) :
    δ ≤ √(2*z*(1-z)) ∧ √(2*z*(1-z)) ≤ 1 := by
  have hz := hδ.trans_le hl
  have hx : δ ≤ 1-z := by linarith
  refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_left zero_le_one).mpr ?_⟩
  · nlinarith only [mul_le_mul hl hx hδ.le hz.le, sq_nonneg δ]
  · nlinarith only [sq_nonneg (z-1/2)]

end QuantumCommon
