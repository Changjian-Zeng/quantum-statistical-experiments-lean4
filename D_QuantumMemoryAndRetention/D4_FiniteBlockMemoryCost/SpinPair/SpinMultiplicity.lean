import SpinEnergyComparison

noncomputable section
namespace SpinGrouped
open QuantumCommon Real Finset

variable {n m b j : ℕ} {p r : ℝ}

def mass (r : ℝ) (n j : ℕ) := r^j * (1-r)^(n-j) * (n.choose j : ℝ)

theorem mass_step (r : ℝ) (h : j < n) :
    ((j:ℝ)+1)*(1-r)*mass r n (j+1) = ((n:ℝ)-j)*r*mass r n j := by
  have e := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_succ_right_eq n j)
  simp only [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_add,Nat.cast_one] at e
  unfold mass
  rw [show n-j = n-(j+1)+1 by omega,pow_succ r,pow_succ (1-r)]
  linear_combination (r^j * r * (1-r)^(n-(j+1)) * (1-r)) * e

theorem mass_max (h : 0 ≤ r) (u : r < 1) (hb : b ≤ n) (he : (n:ℝ)*r = b)
    (hj : j ≤ n) : mass r n j ≤ mass r n b := by
  have hn : 0 < 1-r := by linarith
  have nn (i : ℕ) : 0 ≤ mass r n i := by unfold mass; positivity
  rcases le_total j b with h₁|h₂
  · have e (i : ℕ) (hi : i < b) : mass r n i ≤ mass r n (i+1) := by
      apply le_of_mul_le_mul_left _ (show 0 < ((i:ℝ)+1)*(1-r) by positivity)
      rw [mass_step _ (hi.trans_le hb)]
      have e' : (i:ℝ)+1 ≤ b := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right (by linarith) (nn i)
    exact monotoneOn_of_le_succ (f := mass r n) (s := Set.Iic b) Set.ordConnected_Iic (fun i _ _ hi => e i hi)
      (show j ∈ Set.Iic b from h₁) (show b ∈ Set.Iic b from Set.mem_Iic.mpr le_rfl) h₁
  induction j, h₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_left _ (show 0 < ((i:ℝ)+1)*(1-r) by positivity)
    rw [mass_step _ hj]
    have e' : (b:ℝ) ≤ i := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith) (nn i)

theorem mass_lower (h : 0 ≤ r) (u : r < 1) (hb : b ≤ n) (he : (n:ℝ)*r = b) :
    1 ≤ ((n:ℝ)+1) * mass r n b := by
  have e : ∑ i ∈ range (n+1), mass r n i = 1 := by
    unfold mass
    rw [← add_pow,add_sub_cancel,one_pow]
  simpa only [e,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    (sum_le_sum (s := range (n+1)) (g := fun _ => mass r n b) (f := mass r n)
      (fun i hi => mass_max h u hb he (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem fraction_lower (hb : 2*b ≤ n) : 1 ≤ ((n:ℝ)+1) * spinFraction n b := by
  have h : 2*(b:ℝ) ≤ n := by exact_mod_cast hb
  have d : 0 < (n:ℝ) - b + 1 := by linarith
  unfold spinFraction
  rw [mul_sub,mul_one,← mul_div_assoc,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,
    div_le_iff₀ d]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr h)]

theorem central_lower (hn : 0 < n) (x : spinSpace n) :
    1 ≤ ((n:ℝ)+1)^2 * central x := by
  let b := x.1.val
  let r := (b:ℝ)/n
  have hb : 2*b ≤ n := by unfold b; omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hu : r < 1 := (div_lt_one hn').mpr (by exact_mod_cast (show b < n by omega))
  have he : (n:ℝ)*r = b := mul_div_cancel₀ _ hn'.ne'
  have hi := mass_lower (show 0 ≤ r by unfold r; positivity) hu (by omega : b ≤ n) he
  have hj := fraction_lower hb
  have heq : central x = mass r n b * spinFraction n b := by
    change spinWeight r n b 0 = _
    rw [spinWeight,Nat.sub_zero,Nat.add_zero,spin_fraction (show b ≤ n by omega)]
    unfold mass
    ring
  rw [heq]
  have h := mul_le_mul hi hj zero_le_one (zero_le_one.trans hi)
  rw [one_mul] at h
  exact h.trans_eq (by ring)

theorem weight_lower (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (x : spinSpace n) :
    exp (-rate p x) ≤ ((n:ℝ)+1)^2 * weight p x := by
  rw [weight_eq hp hq hn x,mul_left_comm]
  exact le_mul_of_one_le_right (exp_pos _).le (central_lower hn x)

theorem weighted_ratio {x : spinSpace n} {y : spinSpace m} {l α : ℝ}
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hm : 0 < m)
    (hl : 0 ≤ l) (h : ((m:ℝ)+1)^2 * exp (rate p y - rate p x) * l ≤ α) :
    weight p x * l ≤ α * weight p y := by
  have hi := mul_le_mul_of_nonneg_right (weight_upper hp hq hn x) hl
  have hj := mul_le_mul_of_nonneg_right h (weight_pos hp hq y).le
  apply hi.trans
  apply le_trans _ hj
  have he : exp (-rate p x) = exp (rate p y-rate p x) * exp (-rate p y) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (weight_lower hp hq hm y) (exp_pos (rate p y - rate p x)).le) hl).trans_eq (by ring)

end SpinGrouped
