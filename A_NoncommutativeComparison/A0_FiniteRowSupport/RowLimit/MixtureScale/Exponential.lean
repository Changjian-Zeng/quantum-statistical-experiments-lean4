import MixtureScale.Base

namespace MixtureScale
open Real Set

theorem real_linear (f : ℝ → ℝ) (mono : MonotoneOn f (Ici 0))
    (add : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → f (x+y) = f x + f y)
    (x : ℝ) (hx : 0 ≤ x) : f x = x*f 1 := by
  have hz : f 0 = 0 := by simpa using (add 0 le_rfl 0 le_rfl).symm
  have pos : 0 ≤ f 1 := by
    simpa only [hz] using mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  have scale (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : f (n*y) = n*f y := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add _ (mul_nonneg (Nat.cast_nonneg n) hy) y hy,ih,
        add_mul,one_mul]
  have nat (m : ℕ) : f m = m*f 1 := by simpa only [mul_one] using scale 1 zero_le_one m
  have gap (n : ℕ) : (n:ℝ) * |f x - x * f 1| ≤ f 1 := by
    let m := ⌊(n:ℝ)*x⌋₊
    have nn : 0 ≤ (n:ℝ)*x := mul_nonneg (Nat.cast_nonneg n) hx
    have lo : (m:ℝ) ≤ n*x := Nat.floor_le nn
    have hi : (n:ℝ)*x ≤ ((m+1:ℕ):ℝ) := by
      rw [Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    have a := mono (mem_Ici.mpr (Nat.cast_nonneg m)) (mem_Ici.mpr nn) lo
    have b := mono (mem_Ici.mpr nn) (mem_Ici.mpr (Nat.cast_nonneg (m+1))) hi
    rw [nat,scale x hx] at a
    rw [nat,scale x hx,Nat.cast_succ] at b
    rw [Nat.cast_succ] at hi
    rw [← abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),← abs_mul,abs_le]
    constructor
    · linarith only [a,mul_le_mul_of_nonneg_right hi pos]
    linarith only [b,mul_le_mul_of_nonneg_right lo pos]
  by_contra ne
  have h := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / |f x - x * f 1|)
  exact ((div_lt_iff₀ h).mp hn).not_ge (gap n)

theorem exponential {W : ℝ → ℝ} (w0 : W 0 = 0) (w1 : W 1 = 1)
    (inc : StrictMonoOn W (Ici 0))
    (shift : ∀ x : ℝ, 0 ≤ x → ∀ a : ℝ, 0 ≤ a →
      W (x+a) = W a + W x * (W (1+a)-W a)) :
    (∀ x : ℝ, 0 ≤ x → W x = x) ∨ ∃ c : ℝ, c ≠ 0 ∧
      ∀ x : ℝ, 0 ≤ x → 1 + (exp c - 1)*W x = exp (c*x) := by
  let k (a : ℝ) := W (1+a) - W a
  have kp (a : ℝ) (ha : 0 ≤ a) : 0 < k a :=
    sub_pos.mpr (inc (mem_Ici.mpr ha) (mem_Ici.mpr (add_nonneg zero_le_one ha))
      (lt_add_of_pos_left _ zero_lt_one))
  have kmul (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : 0 ≤ b) : k (a+b) = k a * k b := by
    unfold k
    rw [← add_assoc,shift _ (add_nonneg zero_le_one ha) b hb,shift a ha b hb]
    ring
  have affine (x : ℝ) (hx : 0 ≤ x) : k x = 1 + (k 1 - 1)*W x := by
    have e := shift x hx 1 zero_le_one
    rw [add_comm x,w1] at e
    unfold k
    rw [e,w1]
    ring
  by_cases flat : k 1 = 1
  · left
    have add (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (ha : 0 ≤ a) :
        W (x+a) = W x + W a := by
      have ka : k a = 1 := by simp [affine a ha,flat]
      rw [shift x hx a ha,show W (1+a) - W a = 1 from ka,mul_one,add_comm]
    intro x hx
    simpa only [w1,mul_one] using real_linear W inc.monotoneOn add x hx
  right
  let f (x : ℝ) := (k 1 - 1)*log (k x)
  have mono : MonotoneOn f (Ici 0) := by
    intro x hx y hy le
    have we := inc.monotoneOn hx hy le
    rcases le_total 0 (k 1 - 1) with pos|neg
    · apply mul_le_mul_of_nonneg_left _ pos
      apply log_le_log (kp x hx)
      rw [affine x hx,affine y hy]
      exact add_le_add_right (mul_le_mul_of_nonneg_left we pos) _
    apply mul_le_mul_of_nonpos_left _ neg
    apply log_le_log (kp y hy)
    rw [affine x hx,affine y hy]
    exact add_le_add_right (mul_le_mul_of_nonpos_left we neg) _
  have add (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) : f (x+y) = f x + f y := by
    unfold f
    rw [kmul x hx y hy,log_mul (kp x hx).ne' (kp y hy).ne',mul_add]
  have k₁ := kp 1 zero_le_one
  refine ⟨log (k 1),fun e => flat (by rw [← exp_log k₁,e,exp_zero]),?_⟩
  intro x hx
  rcases hx.eq_or_lt with e|lt
  · simp [← e,w0]
  have hx := lt.le
  have l := real_linear f mono add x hx
  unfold f at l
  rw [mul_left_comm x,mul_comm x] at l
  have e := mul_left_cancel₀ (sub_ne_zero.mpr flat) l
  rw [exp_log k₁,← affine x hx,← e,exp_log (kp x hx)]

end MixtureScale
