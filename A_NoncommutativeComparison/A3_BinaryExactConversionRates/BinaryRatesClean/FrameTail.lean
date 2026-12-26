import LayerChoice

noncomputable section
namespace NearForms
open CongruentForms RegularBridge Filter Real

theorem frame_tail (D : Type) [Fintype D] [DecidableEq D] {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, 24 * (Fintype.card ↥(typeSet D n) : ℝ) ≤ exp (b * n) := by
  filter_upwards [eventually_ge_atTop (24 : ℕ),
    log_small (show 0 < 4*b by positivity) ((Fintype.card D + 1 : ℕ) : ℝ)] with n hn hl
  have a : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have k : (Fintype.card ↥(typeSet D n) : ℝ) ≤ ((n:ℝ)+1)^Fintype.card D := by
    rw [Fintype.card_coe]
    exact_mod_cast type_card D n
  calc
    _ ≤ ((n:ℝ)+1) * ((n:ℝ)+1)^Fintype.card D :=
      mul_le_mul (a.trans (le_add_of_nonneg_right zero_le_one)) k (by positivity) (by positivity)
    _ = ((n:ℝ)+1)^(Fintype.card D+1) := (pow_succ' _ _).symm
    _ ≤ exp (b*n) := by
      rw [← Real.rpow_natCast,rpow_def_of_pos (by positivity : 0 < (n:ℝ)+1),exp_le_exp]
      linarith only [hl]

end NearForms
#print axioms NearForms.frame_tail