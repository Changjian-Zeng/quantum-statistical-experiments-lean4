import Distribution
noncomputable section
namespace WindowBridge
open Real ConsumerShift ConsumerGrid Grid15
set_option maxHeartbeats 1200000

theorem logistic_mono : Monotone logistic := by
  intro x y h
  unfold logistic
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (by gcongr)

theorem logistic_ratio {x z : ℝ} (hx : 0 < x) (hz : x < z) :
    logistic (log x - log (z-x)) = x/z := by
  have h := sub_pos.mpr hz
  have hz' := hx.trans hz
  rw [logistic, neg_sub, exp_sub, exp_log h, exp_log hx]
  field_simp
  ring

theorem tails (h ε : ℝ) (M : ℤ) (hh : 0 < h) (he : 0 ≤ ε)
    (hm : 0 ≤ M) (hM : 2 ≤ (M:ℝ)*ε) :
    0 < total h ε M ∧ ∃ R : ℝ, 0 ≤ R ∧
      (∀ b, logistic (b-R) ≤ distribution h ε M b) ∧
      (∀ b, distribution h ε M b ≤ logistic (b+R)) := by
  let S := accum h ε
  let Z := total h ε M
  have mon : Monotone S := accum_mono _ _
  have dl := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  have dr := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hh))
  have sp (j : ℤ) : 0 < S j := by
    rcases le_total j 0 with hj|hj
    · rw [show S j = _ from (left_tail hh he j hj).1]
      exact div_pos (exp_pos _) dl
    · apply lt_of_lt_of_le _ (mon hj)
      rw [show S 0 = _ from (left_tail hh he 0 le_rfl).1]
      exact div_pos (exp_pos _) dl
  have st (j : ℤ) : S j < Z := by
    rcases le_total M j with hj|hj
    · apply sub_pos.mp
      rw [show Z - S j = _ from (right_tail hh he hM j hj).1]
      exact div_pos (mul_pos (mass_pos _ _ _) (exp_pos _)) dr
    · exact (mon hj).trans_lt (lt_add_of_pos_right _ (div_pos (mass_pos _ _ _) dr))
  have hp : 0 < Z := (sp 0).trans (st 0)
  have cp (j : ℤ) := sub_pos.mpr (st j)
  have l (j : ℤ) (hj : j ≤ 0) : log (S j) = j*h + log (S 0) := by
    rw [show S j = _ from (left_tail hh he j hj).1,
        show S 0 = _ from (left_tail hh he 0 le_rfl).1,
        log_div (exp_pos _).ne' dl.ne', log_div (exp_pos _).ne' dl.ne', log_exp,log_exp]
    push_cast
    ring
  have r (j : ℤ) (hj : M ≤ j) : log (Z-S j) = log (Z-S M) + ((M:ℝ)-j)*h := by
    rw [show Z-S j = _ from (right_tail hh he hM j hj).1,
        show Z-S M = _ from (right_tail hh he hM M le_rfl).1]
    simp only [sub_self,zero_mul,exp_zero,mul_one]
    rw [log_div (mul_pos (mass_pos _ _ _) (exp_pos _)).ne' dr.ne',
      log_div (mass_pos _ _ _).ne' dr.ne', log_mul (mass_pos _ _ _).ne' (exp_pos _).ne', log_exp]
    ring
  let R := max 0 (max (log Z - log (S 0) + M*h + h) (log Z - log (Z-S M)))
  have rl : log Z - log (S 0) + M*h + h ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have ru : log Z - log (Z-S M) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have mh := mul_nonneg (show (0:ℝ) ≤ M by exact_mod_cast hm) hh.le
  have bound (b : ℝ) : logistic (b-R) ≤ distribution h ε M b ∧
      distribution h ε M b ≤ logistic (b+R) := by
    let j : ℤ := ⌊b/h⌋
    have jb : (j:ℝ)*h ≤ b := (le_div_iff₀ hh).mp (Int.floor_le _)
    have bj : b < ((j:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
    have a := log_le_log (sp j) (st j).le
    have c := log_le_log (cp j) (sub_le_self Z (sp j).le)
    change logistic (b-R) ≤ S j / Z ∧ S j / Z ≤ logistic (b+R)
    rw [← logistic_ratio (sp j) (st j)]
    constructor
    · apply logistic_mono
      rcases le_total j 0 with hj|hj
      · linarith only [l j hj, rl, mh, c, bj]
      have sj := log_le_log (sp 0) (mon hj)
      rcases le_total j M with hk|hk
      · have ij : (j:ℝ) ≤ M := by exact_mod_cast hk
        linarith only [mul_le_mul_of_nonneg_right ij hh.le, sj, rl, c, bj]
      · have cm := log_le_log (cp M) (sub_le_self Z (sp M).le)
        linarith only [r j hk, sj, rl, cm, bj]
    · apply logistic_mono
      rcases le_total M j with hj|hj
      · linarith only [r j hj, ru, a, jb, mh]
      have sj := log_le_log (cp M) (sub_le_sub_left (mon hj) Z)
      rcases le_total j 0 with hk|hk
      · have s0 := log_le_log (sp 0) (st 0).le
        linarith only [l j hk, ru, s0, sj, jb]
      · have ij : (0:ℝ) ≤ j := by exact_mod_cast hk
        linarith only [mul_nonneg ij hh.le, sj, ru, a, jb]
  exact ⟨hp, R, le_max_left _ _, fun b => (bound b).1, fun b => (bound b).2⟩

end WindowBridge
#print axioms WindowBridge.logistic_mono
#print axioms WindowBridge.logistic_ratio
#print axioms WindowBridge.tails
