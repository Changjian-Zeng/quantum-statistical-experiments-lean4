import Mathlib

namespace FixedCatalystBridge

variable {p q n m s D : ℕ}

theorem memory_ceiling (hp : 0 < p) (h : q*m ≤ p*n) :
    (q*m) ⌈/⌉ p ≤ n ∧ q*m ≤ p*((q*m) ⌈/⌉ p) ∧
      (((q*m) ⌈/⌉ p : ℕ):ℝ)+1 ≤ ((q:ℝ)+1)*((m:ℝ)+1) := by
  refine ⟨(ceilDiv_le_iff_le_mul hp).mpr h,(ceilDiv_le_iff_le_mul hp).mp le_rfl,?_⟩
  have ht : (q*m) ⌈/⌉ p ≤ q*m :=
    (ceilDiv_le_iff_le_mul hp).mpr (Nat.le_mul_of_pos_left _ hp)
  exact_mod_cast (show (q*m) ⌈/⌉ p+1 ≤ (q+1)*(m+1) by nlinarith)

theorem memory_floor (hp : 0 < p) (hq : 0 < q) :
    m ≤ p * (q*(m/p)+1) := by
  exact (Nat.lt_mul_div_succ m hp).le.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hq) _))

theorem memory_compare (hp : 0 < p) (hm : m ≤ p*(s+1)) (hn : n-s ≤ D+q) :
    max 1 ((m:ℝ) / ((D:ℝ)+1)^3) ≤
      ((p:ℝ)*(((q:ℝ)+1)^3+1)) * max 1 ((s:ℝ) / (((n-s:ℕ):ℝ)+1)^3) := by
  let r := max 1 ((s:ℝ) / (((n-s:ℕ):ℝ)+1)^3)
  have h1 : 1 ≤ r := le_max_left _ _
  have hr : 0 ≤ r := zero_le_one.trans h1
  have h2 : (s:ℝ) ≤ r * (((n-s:ℕ):ℝ)+1)^3 :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have h3 : ((n-s:ℕ):ℝ)+1 ≤ ((q:ℝ)+1)*((D:ℝ)+1) := by
    have h' : ((n-s:ℕ):ℝ) ≤ D+(q:ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) q)]
  have h4 : 1 ≤ ((D:ℝ)+1)^3 :=
    one_le_pow₀ (by simp)
  apply max_le
  · apply one_le_mul_of_one_le_of_one_le _ h1
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hp)
      (le_add_of_nonneg_left (by positivity))
  rw [div_le_iff₀ (by positivity)]
  calc
    (m:ℝ) ≤ p*((s:ℝ)+1) := by exact_mod_cast hm
    _ ≤ p*(r*(((q:ℝ)+1)*((D:ℝ)+1))^3 + r*((D:ℝ)+1)^3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h3 3) hr)) (one_le_mul_of_one_le_of_one_le h1 h4)
    _ = _ := by unfold r; ring

variable {e k b : ℕ}

theorem memory_lower_scale {c : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (hl : n-q*(m/p) ≤ p*n-q*m+q)
    (hs : c * (max 1 (((q*(m/p):ℕ):ℝ) / (((n-q*(m/p):ℕ):ℝ)+1)^3))^e ≤ k) :
    (c / ((p:ℝ)*(((q:ℝ)+1)^3+1))^e) *
      (max 1 ((m:ℝ) / (((p*n-q*m:ℕ):ℝ)+1)^3))^e ≤ k := by
  apply le_trans _ hs
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,
    mul_comm (_ ^ e),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (memory_compare hp (memory_floor hp hq) hl) e) hc.le

theorem memory_upper_scale {C : ℝ} (hc : 0 < C) (hp : 0 < p) (lo : q*m ≤ p*n)
    (hs : (k:ℝ) ≤ C * ((((q*m) ⌈/⌉ p:ℕ):ℝ)+1)^e) :
    ((b*k:ℕ):ℝ) ≤ (b*C*((q:ℝ)+1)^e)*((m:ℝ)+1)^e := by
  rw [Nat.cast_mul,mul_assoc,← mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (memory_ceiling hp lo).2.2 e) hc.le))
    (by positivity)

end FixedCatalystBridge
