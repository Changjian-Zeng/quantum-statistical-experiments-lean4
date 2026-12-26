import LatticeReturn.Moments

noncomputable section
namespace LatticeReturn.Family
open Real

def center := (1 + cosh (1/2)) / 2
def cost := log center

theorem center_gt : 1 < center := by
  unfold center
  linarith [one_lt_cosh.mpr (by norm_num : (1:ℝ)/2 ≠ 0)]

theorem cost_pos : 0 < cost := log_pos center_gt

theorem cost_small : cost ≤ 1/10 := by
  have e : exp (1/2) ^ 2 < 3 := by
    rw [sq,← exp_add,show (1:ℝ)/2+1/2 = 1 by ring]
    exact exp_one_lt_three
  have le : exp (1/2) ≤ 26/15 := by nlinarith
  have g : exp (-(1/2)) ≤ 2/3 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (1/2)]
  refine (log_le_sub_one_of_pos (zero_lt_one.trans center_gt)).trans ?_
  unfold center
  rw [cosh_eq]
  linarith

def q (b : ℝ) := (center-1) / (cosh (b*(1/2))-1)

theorem denom_pos {b : ℝ} (hb : 1 < b) : 0 < cosh (b*(1/2))-1 :=
  sub_pos.mpr (one_lt_cosh.mpr (by have h : 0 < b := zero_lt_one.trans hb; positivity))

theorem q_pos {b : ℝ} (hb : 1 < b) : 0 < q b :=
  div_pos (sub_pos.mpr center_gt) (denom_pos hb)

theorem q_small {b : ℝ} (hb : 1 < b) : q b < 1 := by
  rw [q,div_lt_iff₀ (denom_pos hb),one_mul]
  have e := cosh_strictMonoOn (show (1:ℝ)/2 ∈ Set.Ici 0 by simp)
    (show b*(1/2) ∈ Set.Ici (0:ℝ) by rw [Set.mem_Ici]; linarith) (by linarith)
  unfold center
  linarith [one_lt_cosh.mpr (by norm_num : (1:ℝ)/2 ≠ 0)]

theorem q_identity {b : ℝ} (hb : 1 < b) :
    q b * (cosh (b*(1/2))-1) = (cosh (1/2)-1)/2 := by
  rw [q,div_mul_cancel₀ _ (denom_pos hb).ne',center]
  ring

theorem growth {b : ℝ} (hb : 6 < b) :
    b^3/432 ≤ cosh (b*(1/2))-1 := by
  have le := pow_le_pow_left₀ (show (0:ℝ) ≤ b/6 + 1 by linarith) (add_one_le_exp (b/6)) 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ)*(b/6)=b*(1/2) by push_cast; ring] at le
  rw [cosh_eq]
  nlinarith [exp_pos (-(b*(1/2))),sq_nonneg b]

theorem wide_scale {v : ℝ} (hv : 0 < v) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 < (2:ℝ)^n ∧ q (2^n) * ((2:ℝ)^n)^2 < v := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 6 (432*(center-1)/v)) (by norm_num : (1:ℝ)<2)
  obtain ⟨gt,hu⟩ := max_lt_iff.mp hn
  have hn' : 1 ≤ n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at gt
    norm_num at gt
  let b := (2:ℝ)^n
  have hb : 1 < b := by unfold b; linarith
  refine ⟨n,hn',hb,?_⟩
  change q b * b^2 < v
  rw [q,div_mul_eq_mul_div,div_lt_iff₀ (denom_pos hb)]
  have h : 432*(center-1) < b*v := (div_lt_iff₀ hv).mp hu
  calc
    _ < v*(b^3/432) := by nlinarith only [mul_lt_mul_of_pos_right h (by positivity : 0 < b^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (growth gt) hv.le

def target (k : ℕ) := exp (-2*(cost*((k:ℝ)-1/2)))/2

theorem target_pos (k : ℕ) : 0 < target k := half_pos (exp_pos _)

theorem target_lt {k : ℕ} (hk : 2 ≤ k) : target k < 1/2 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have e : 0 < cost*((k:ℝ)-1/2) := mul_pos cost_pos (by linarith)
  exact div_lt_div_of_pos_right (exp_lt_one_iff.mpr (by linarith)) (by norm_num)

theorem target_eq (k : ℕ) :
    log (sqrt ((1/2) / target k)) = cost*((k:ℝ)-1/2) := by
  rw [target,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),log_sqrt (by positivity),
    log_div one_ne_zero (exp_pos _).ne',log_one,log_exp]
  ring

theorem choose_mix {w v : ℝ} (hw : w < v) (hv : v < 1/2) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (1-a)/2 + a*w = v := by
  have h : 0 < 1/2-w := by linarith
  let a := (1/2-v)/(1/2-w)
  have ha : a*(1/2-w) = 1/2-v := div_mul_cancel₀ _ h.ne'
  refine ⟨a,div_pos (by linarith) h,(div_lt_iff₀ h).mpr (by linarith),?_⟩
  linarith

end LatticeReturn.Family
