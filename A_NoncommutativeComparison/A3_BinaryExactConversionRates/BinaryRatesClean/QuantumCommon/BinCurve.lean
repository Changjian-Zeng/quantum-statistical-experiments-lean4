import QuantumCommon.BinSlope

/-! A quantitative lower bound on the curvature of a finite binomial average. -/

namespace QuantumCommon
open Finset
noncomputable section
set_option maxHeartbeats 700000

/-- A division-free certificate for adjacent binomial coefficients. -/
lemma binCurve_local {a b u w v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (he : (b + 1) * u = a * w) (hf : (a + 1) * v = b * w) :
    (a + b) * w ≤ (a + b + 2) * Real.sqrt (u * v) + u + v := by
  have hx := Real.sqrt_nonneg (u * v)
  have heq : (a + b + 2) * (Real.sqrt (u * v))^2 =
      w * ((a + b) * w - u - v) := by
    rw [Real.sq_sqrt (mul_nonneg hu hv)]
    linear_combination (v + w) * he + (u + w) * hf
  have hn : 0 < a + b + 2 := by positivity
  have hle : Real.sqrt (u * v) ≤ w := by
    have hs : (Real.sqrt (u * v))^2 ≤ w^2 := by
      apply le_of_mul_le_mul_left _ hn
      rw [heq]
      nlinarith only [mul_nonneg hw hu, mul_nonneg hw hv, sq_nonneg w]
    nlinarith only [hw, hx, hs]
  rcases hw.eq_or_lt with h | h
  · rw [← h, mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ h
  have hxw := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle hx) hn.le
  nlinarith only [hxw, heq]

/-- Right shift with zero padding at the lower endpoint. -/
def binCurve_shift (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => binWeight N i

lemma binCurve_nonneg (N i : ℕ) : 0 ≤ binWeight N i := by
  unfold binWeight
  positivity

lemma binCurve_shift_nonneg (N i : ℕ) : 0 ≤ binCurve_shift N i := by
  cases i
  · exact le_rfl
  · exact binCurve_nonneg _ _

/-- Shifting toward larger indices loses only the contribution at zero. -/
lemma binCurve_left (N : ℕ) (h : ℕ → ℝ) (hp : ∀ i, 0 ≤ h i) (j : ℕ) :
    (∑ i ∈ range (N+1), binWeight N (i+1) * h (j+1+i)) ≤ binMean N h j := by
  unfold binMean
  have he : binWeight N (N+1) = 0 := by
    simp [binWeight]
  rw [sum_range_succ, he, zero_mul, add_zero, sum_range_succ' (fun i => binWeight N i * h (j+i)) N]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (binCurve_nonneg _ _) (hp _))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [show j+1+i = j+(i+1) by omega]

/-- Shifting toward smaller indices loses only the last contribution. -/
lemma binCurve_right (N : ℕ) (h : ℕ → ℝ) (hp : ∀ i, 0 ≤ h i) (j : ℕ) :
    (∑ i ∈ range (N+1), binCurve_shift N i * h (j+1+i)) ≤ binMean N h (j+2) := by
  unfold binMean
  rw [sum_range_succ', binCurve_shift, zero_mul, add_zero,
    sum_range_succ (fun i => binWeight N i * h (j+2+i)) N]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (binCurve_nonneg _ _) (hp _))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [binCurve_shift, show j+1+(i+1) = j+2+i by omega]

lemma binCurve_weight_eq (N i : ℕ) :
    ((i:ℝ) + 1) * binWeight N (i+1) = ((N-i:ℕ):ℝ) * binWeight N i := by
  unfold binWeight
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm ((i:ℝ) + 1), mul_comm ((N-i:ℕ):ℝ)]
  congr 1
  exact_mod_cast Nat.choose_succ_right_eq N i

lemma binCurve_shift_eq (N i : ℕ) (hi : i ≤ N) :
    (((N-i:ℕ):ℝ) + 1) * binCurve_shift N i = (i:ℝ) * binWeight N i := by
  cases i with
  | zero => simp [binCurve_shift]
  | succ i =>
    rw [binCurve_shift, Nat.cast_succ, binCurve_weight_eq]
    have e : ((N-i:ℕ):ℝ) = ((N-(i+1):ℕ):ℝ) + 1 := by
      exact_mod_cast (show N - i = N - (i+1) + 1 by omega)
    rw [e]

lemma binCurve_cauchy (s : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∑ i ∈ s, Real.sqrt (u i * v i) ≤ Real.sqrt ((∑ i ∈ s, u i) * ∑ i ∈ s, v i) := by
  rw [Real.sqrt_mul (sum_nonneg (s := s) (fun i _ => hu i))]
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le s hu hv)
  exact le_of_eq (sum_congr rfl fun i _ => Real.sqrt_mul (hu i) _)

/-- The curvature estimate holds for every nonnegative input. The mean
    values at the two extremes absorb the boundary terms. -/
theorem binCurve_certificate (N : ℕ) (h : ℕ → ℝ) (hp : ∀ i, 0 ≤ h i) (j : ℕ) :
    (N:ℝ) * binMean N h (j+1) ≤
      (N + 2:ℝ) * Real.sqrt (binMean N h j * binMean N h (j+2)) +
      binMean N h j + binMean N h (j+2) := by
  let s := range (N+1)
  let u := fun i => binCurve_shift N i * h (j+1+i)
  let v := fun i => binWeight N (i+1) * h (j+1+i)
  have hu : ∀ i, 0 ≤ u i :=
    fun i => mul_nonneg (binCurve_shift_nonneg _ _) (hp _)
  have hv : ∀ i, 0 ≤ v i :=
    fun i => mul_nonneg (binCurve_nonneg _ _) (hp _)
  have hu' : ∑ i ∈ s, u i ≤ binMean N h (j+2) := binCurve_right N h hp j
  have hv' : ∑ i ∈ s, v i ≤ binMean N h j := binCurve_left N h hp j
  have hU : 0 ≤ ∑ i ∈ s, u i := sum_nonneg fun i _ => hu i
  have hV : 0 ≤ ∑ i ∈ s, v i := sum_nonneg fun i _ => hv i
  have hcs : ∑ i ∈ s, Real.sqrt (u i * v i) ≤
      Real.sqrt (binMean N h j * binMean N h (j+2)) := by
    apply (binCurve_cauchy s u v hu hv).trans
    apply Real.sqrt_le_sqrt
    rw [mul_comm]
    exact mul_le_mul hv' hu' hU (hV.trans hv')
  calc
    (N:ℝ) * binMean N h (j+1) ≤
        ∑ i ∈ s, ((N + 2:ℝ) * Real.sqrt (u i * v i) + v i + u i) := by
      unfold binMean
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
      have e : (i:ℝ) + ((N-i:ℕ):ℝ) = N := by
        rw [Nat.cast_sub hi']
        ring
      have m := binCurve_local (Nat.cast_nonneg (α := ℝ) i)
        (Nat.cast_nonneg (α := ℝ) (N-i)) (hu i)
        (mul_nonneg (binCurve_nonneg N i) (hp (j+1+i))) (hv i)
        (by dsimp [u]; rw [← mul_assoc, binCurve_shift_eq N i hi', mul_assoc])
        (by dsimp [v]; rw [← mul_assoc, binCurve_weight_eq N i, mul_assoc])
      rw [e] at m
      simpa only [add_right_comm _ (u i) (v i)] using m
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcs (by positivity)) hv') hu'

/-- A uniform version. In the nontrivial case the geometric mean
    lies between half the central term and the central term. A secant
    estimate for its square improves the denominator by three. -/
lemma binCurve_sharpen {n a b c q : ℝ}
    (hn : 0 ≤ n) (hb : 0 < b) (hl : b ≤ 2 * a) (hu : b ≤ 2 * c)
    (hc : n * b ≤ (n + 2) * Real.sqrt (a * c) + a + c)
    (hq : 0 ≤ q) (hbound : q ≤ 1 - 9 / (2 * (n + 5))) (hac : 0 ≤ a * c) :
    q^2 * b^2 ≤ a * c := by
  have hn' : 0 < n + 5 := by positivity
  rw [← mul_pow]
  rcases le_total (a * c) (b^2) with ht | ht
  · have hx := Real.sq_sqrt hac
    have hx0 := Real.sqrt_nonneg (a * c)
    have he : Real.sqrt (a * c) ≤ b := by nlinarith only [hx, hx0, hb, ht]
    have hf : b ≤ 2 * Real.sqrt (a * c) := by
      have hprod := mul_le_mul hl hu hb.le (hb.le.trans hl)
      nlinarith only [hprod, hx, hx0, hb]
    have hs : a + c ≤ 3 * Real.sqrt (a * c) - b / 2 := by
      apply le_of_mul_le_mul_left _ hb
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
        mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf), hx]
    have hq' := (div_le_iff₀ (show 0 < 2 * (n+5) by positivity)).mp
      (show 9 / (2 * (n+5)) ≤ 1 - q by linarith only [hbound])
    have h : q * b ≤ Real.sqrt (a * c) := by
      apply le_of_mul_le_mul_left _ hn'
      nlinarith only [hs, hc, mul_le_mul_of_nonneg_right hq' hb.le]
    exact (pow_le_pow_left₀ (mul_nonneg hq hb.le) h 2).trans_eq (Real.sq_sqrt hac)
  · have hq' : q ≤ 1 := hbound.trans (sub_le_self _ (by positivity))
    exact (pow_le_pow_left₀ (mul_nonneg hq hb.le)
      (mul_le_of_le_one_left hb.le hq') 2).trans ht

theorem binCurve_lower_general (N : ℕ) (h : ℕ → ℝ) (hp : ∀ i, 0 < h i)
    (hl : ∀ i, h i ≤ 2 * h (i+1)) (hu : ∀ i, h (i+1) ≤ 2 * h i)
    (j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hbound : q ≤ 1 - 9 / (2 * ((N:ℝ) + 5))) :
    q^2 * (binMean N h (j+1))^2 ≤ binMean N h j * binMean N h (j+2) := by
  have hpos := binMean_pos N h hp
  exact binCurve_sharpen (Nat.cast_nonneg N) (hpos (j+1))
    (binMean_upper N h hu j) (binMean_lower N h hl (j+1))
    (binCurve_certificate N h (fun i => (hp i).le) j) hq hbound
    (mul_nonneg (hpos j).le (hpos (j+2)).le)

theorem binCurve_lower (N : ℕ) (hN : 6 ≤ N) (h : ℕ → ℝ)
    (hp : ∀ i, 0 < h i) (hl : ∀ i, h i ≤ 2 * h (i+1))
    (hu : ∀ i, h (i+1) ≤ 2 * h i) (j : ℕ) :
    (1 - 6 / ((N:ℝ)+1))^2 * (binMean N h (j+1))^2 ≤
      binMean N h j * binMean N h (j+2) := by
  have hn : (6:ℝ) ≤ N := by exact_mod_cast hN
  apply binCurve_lower_general N h hp hl hu j
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end
end QuantumCommon
