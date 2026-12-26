import SpinLines

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped Real
set_option maxHeartbeats 1200000
variable {n m : ℕ} {p : ℝ}

def rescale (n m j : ℕ) : ℕ := ⌊(m:ℝ)*((j:ℝ)/n)⌋₊

theorem rescale_le (n m j : ℕ) :
    (rescale n m j:ℝ) ≤ (m:ℝ)*((j:ℝ)/n) := Nat.floor_le (by positivity)

theorem rescale_fit (m : ℕ) (x : spinSpace n) :
    2*rescale n m x.1.val + rescale n m x.2.val ≤ m := by
  by_cases hn : n = 0
  · subst n
    simp [rescale]
  have t : 2*(x.1.val:ℝ)+x.2.val ≤ n := by
    exact_mod_cast (show 2*x.1.val+x.2.val ≤ n by omega)
  have t' : (2*(x.1.val:ℝ)+x.2.val)/n ≤ 1 :=
    (div_le_one (by positivity)).mpr t
  suffices 2*(rescale n m x.1.val:ℝ) + rescale n m x.2.val ≤ m by exact_mod_cast this
  rw [add_div, mul_div_assoc] at t'
  linarith only [rescale_le n m x.1.val,rescale_le n m x.2.val,
    mul_le_mul_of_nonneg_left t' (Nat.cast_nonneg (α := ℝ) m)]

def scale (m : ℕ) (x : spinSpace n) : spinSpace m := by
  have h := rescale_fit m x
  exact ⟨⟨rescale n m x.1.val,by omega⟩,⟨rescale n m x.2.val,by dsimp; omega⟩⟩

theorem scale_block (m : ℕ) (x : spinSpace n) :
    (scale m x).1.val = ⌊(m:ℝ)*((x.1.val:ℝ)/n)⌋₊ := rfl

theorem scale_position (m : ℕ) (x : spinSpace n) :
    (scale m x).2.val = ⌊(m:ℝ)*((x.2.val:ℝ)/n)⌋₊ := rfl

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : y-x ≤ y*log (y/x) := by
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [log_div hx.ne' hy.ne',mul_sub y (x/y),mul_div_cancel₀ _ hy.ne',mul_one] at e
  rw [log_div hy.ne' hx.ne']
  linarith

theorem divergence_nonneg {x : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ spinDiv x p := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,spinDiv,zero_mul,zero_add,sub_zero,one_mul,one_div,log_inv]
    exact neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  unfold spinDiv
  linarith only [log_tangent hp h,log_tangent (show 0 < 1-p by linarith) (sub_pos.mpr hx')]

theorem zero_divergence {x : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hx : 0 < x) (hx' : x < 1) :
    spinDiv 0 p - spinDiv x p ≤ x*(1-log x) := by
  have l := log_tangent zero_lt_one (sub_pos.mpr hx')
  rw [div_one] at l
  have pq : 0 < 1-p := by linarith
  have h := log_le_log hp (show p ≤ 1-p by linarith)
  rw [spinDiv,zero_mul,zero_add,sub_zero,one_mul,one_div,log_inv,spinDiv,
    log_div hx.ne' hp.ne',log_div (sub_pos.mpr hx').ne' pq.ne']
  linarith only [l,mul_le_mul_of_nonneg_left h hx.le]

theorem scale_divergence (hp : 0 < p) (hp' : p < 1/2) (hm : 0 < m) (hmn : m ≤ n)
    (x : spinSpace n) :
    (m:ℝ)*spinDiv (((scale m x).1.val:ℝ)/m) p ≤
      (m:ℝ)*spinDiv ((x.1.val:ℝ)/n) p + 1 + log (n:ℝ) := by
  have hn := hm.trans_le hmn
  have np : 0 < (n:ℝ) := by positivity
  have mp : 0 < (m:ℝ) := by positivity
  have hi : (x.1.val:ℝ)/n < 1 :=
    (div_lt_one np).mpr (by exact_mod_cast (show x.1.val < n by omega))
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  by_cases h : (scale m x).1.val = 0
  · have b := Nat.lt_floor_add_one ((m:ℝ)*((x.1.val:ℝ)/n))
    rw [← scale_block,h,Nat.cast_zero,zero_add] at b
    rw [h,Nat.cast_zero,zero_div]
    by_cases z : x.1.val = 0
    · rw [z,Nat.cast_zero,zero_div]
      linarith
    have hp₀ : 0 < (x.1.val:ℝ)/n := by positivity
    have e := log_le_log (one_div_pos.mpr np) (div_le_div_of_nonneg_right
      (show (1:ℝ) ≤ x.1.val by exact_mod_cast Nat.pos_of_ne_zero z) np.le)
    rw [one_div,log_inv] at e
    have g : 1-log ((x.1.val:ℝ)/n) ≤ 1+log (n:ℝ) := by linarith
    have l := mul_le_mul_of_nonneg_left (zero_divergence hp hp' hp₀ hi) mp.le
    linarith only [l,mul_le_mul_of_nonneg_left g (mul_pos mp hp₀).le,
      mul_le_mul_of_nonneg_right b.le (show 0 ≤ 1+log (n:ℝ) by linarith)]
  have hl : 1/(m:ℝ) ≤ ((scale m x).1.val:ℝ)/m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero h) mp.le
  have l := Bounds.round_div (scale m x).1 hp hp' (one_div_pos.mpr mp) hm hi
    (by positivity) hl (scale_block m x)
  rw [one_div,log_inv] at l
  linarith only [l,log_le_log mp (Nat.cast_le.mpr hmn)]

theorem scale_rate (hp : 0 < p) (hp' : p < 1/2) (hm : 0 < m) (hmn : m ≤ n)
    (x : spinSpace n) :
    rate p (scale m x) ≤ (m:ℝ)/n * rate p x + 1 + log (n:ℝ) := by
  have hn := hm.trans_le hmn
  have hi : ((scale m x).2.val:ℝ) ≤ (m:ℝ)*((x.2.val:ℝ)/n) := rescale_le n m x.2.val
  unfold rate
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at hi
  linarith only [scale_divergence hp hp' hm hmn x,
    mul_le_mul_of_nonneg_left hi (spin_slope_pos hp hp').le]

theorem scale_excess (hp : 0 < p) (hp' : p < 1/2) (hm : 0 < m) (hmn : m ≤ n)
    (x : spinSpace n) :
    rate p (scale m x) - rate p x ≤ 1 + log (n:ℝ) := by
  have hn := hm.trans_le hmn
  have hi : (x.1.val:ℝ)/n < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show x.1.val < n by omega))
  have h : 0 ≤ rate p x := by
    unfold rate
    exact add_nonneg (mul_nonneg (by positivity) (divergence_nonneg hp hp' (by positivity) hi))
      (mul_nonneg (spin_slope_pos hp hp').le (by positivity))
  have r : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hmn)
  linarith only [scale_rate hp hp' hm hmn x,mul_le_mul_of_nonneg_right r h]

theorem scale_cells {I J : Type} {β C d : ℝ} (u : I ↪ spinSpace n) (R : I → J → ℂ)
    (hp : 0 < p) (hp' : p < 1/2) (hm : 0 < m) (hmn : m ≤ n)
    (hd : 1 + log (n:ℝ) ≤ β*d)
    (h : ∀ i j, ‖R i j‖ ≤ factor (2*β) C d) :
    SmallCells p β C d u (scale m ∘ u) R := by
  have hn := hm.trans_le hmn
  have l : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have t : 1 ≤ exp (β*d) := one_le_exp_iff.mpr (by linarith)
  have e : exp (β*d)*factor (2*β) C d = factor β C d := by
    rw [factor,factor,mul_left_comm,← exp_add]
    congr 2
    ring
  intro i j
  have f := (mul_le_mul_of_nonneg_left (h i j) (exp_pos (β*d)).le).trans_eq e
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) t).trans f,
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((scale_excess hp hp' hm hmn (u i)).trans hd))
      (norm_nonneg _)).trans f⟩

end SpinLattice
