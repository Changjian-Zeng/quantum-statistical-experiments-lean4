import QuantumCommon.BinBase

/-! Positive log-concave slopes for the dyadic binomial table. -/
noncomputable section
namespace QuantumCommon
open Finset
set_option maxHeartbeats 900000

/-- The first difference before binomial averaging. -/
def binSlopeRaw (t : ℝ) (j : ℕ) : ℝ :=
  binH (fun k => binG (2^k * t)) j

theorem binSlopeRaw_formula (t : ℝ) (ht : 0 < t) (j : ℕ) :
    binSlopeRaw t j = 2^j * t / ((1 + 2^j * t) * (1 + 2 * (2^j * t))) := by
  simp only [binSlopeRaw, binH, binG]
  rw [pow_succ', mul_assoc]
  field_simp
  ring

theorem binSlopeRaw_pos (t : ℝ) (ht : 0 < t) (j : ℕ) : 0 < binSlopeRaw t j := by
  rw [binSlopeRaw_formula t ht]
  positivity

theorem binSlopeRaw_ratio (t : ℝ) (ht : 0 < t) (j : ℕ) :
    binSlopeRaw t (j+1) / binSlopeRaw t j = 2 * (1 + 2^j * t) / (1 + 4 * (2^j * t)) := by
  rw [binSlopeRaw_formula t ht, binSlopeRaw_formula t ht, pow_succ', mul_assoc]
  field_simp
  ring

theorem binSlopeRaw_lower (t : ℝ) (ht : 0 < t) (j : ℕ) :
    binSlopeRaw t j ≤ 2 * binSlopeRaw t (j+1) := by
  have hb : 1/2 ≤ binSlopeRaw t (j+1) / binSlopeRaw t j := by
    rw [binSlopeRaw_ratio t ht, le_div_iff₀ (by positivity)]
    linarith
  linarith only [(le_div_iff₀ (binSlopeRaw_pos t ht j)).mp hb]

theorem binSlopeRaw_upper (t : ℝ) (ht : 0 < t) (j : ℕ) :
    binSlopeRaw t (j+1) ≤ 2 * binSlopeRaw t j := by
  rw [← div_le_iff₀ (binSlopeRaw_pos t ht j), binSlopeRaw_ratio t ht,
    div_le_iff₀ (by positivity)]
  linarith only [show 0 < (2:ℝ)^j * t by positivity]

theorem binSlopeRaw_concave (t : ℝ) (ht : 0 < t) (j : ℕ) :
    binSlopeRaw t j * binSlopeRaw t (j+2) ≤ (binSlopeRaw t (j+1))^2 := by
  rw [mul_comm, sq, ← div_le_div_iff₀ (binSlopeRaw_pos t ht (j+1)) (binSlopeRaw_pos t ht j),
    binSlopeRaw_ratio t ht (j+1), binSlopeRaw_ratio t ht j, pow_succ',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 < (2:ℝ)^j * t by positivity]

theorem binF_shift (N : ℕ) (t : ℝ) (k : ℕ) :
    binF N (2^k * t) = binMean N (fun i => binG (2^i * t)) k := by
  unfold binF binMean
  apply sum_congr rfl
  intro i _
  simp only [Nat.zero_add, Nat.add_comm k i, pow_add, mul_assoc]

theorem binSlope_eq (N : ℕ) (t : ℝ) :
    binH (fun k => binF N (2^k * t)) = binMean N (binSlopeRaw t) := by
  funext j
  simp only [binH, binF_shift, binMean, binSlopeRaw, mul_sub, sum_sub_distrib,
    Nat.add_right_comm j 1]

theorem binMean_formula (N : ℕ) (h : ℕ → ℝ) (j : ℕ) :
    binMean N h j = (∑ i ∈ range (N+1), (N.choose i : ℝ) * h (j+i)) / 2^N := by
  unfold binMean binWeight
  simp only [div_mul_eq_mul_div, sum_div]

/-- Pascal's identity with the initial and terminal terms retained. -/
theorem binMean_succ (N : ℕ) (h : ℕ → ℝ) (j : ℕ) :
    binMean (N+1) h j = (binMean N h j + binMean N h (j+1)) / 2 := by
  let w (i : ℕ) := h (j+i)
  have shift : binMean N h (j+1) =
      (∑ i ∈ range (N+1), (N.choose i : ℝ) * w (i+1)) / 2^N := by
    simp only [binMean_formula, w, Nat.add_right_comm j 1, Nat.add_assoc]
  rw [shift, binMean_formula, binMean_formula, pow_succ, ← add_div, ← div_mul_eq_div_div]
  change (∑ i ∈ range (N+1+1), ((N+1).choose i : ℝ) * w i) / _ =
    ((∑ i ∈ range (N+1), (N.choose i : ℝ) * w i) +
      ∑ i ∈ range (N+1), (N.choose i : ℝ) * w (i+1)) / _
  congr 1
  rw [sum_range_succ' _ (N+1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [sum_range_succ (fun k => (N.choose (k+1) : ℝ) * w (k+1)) N]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  rw [sum_range_succ' (fun k => (N.choose k : ℝ) * w k) N]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  ring

theorem binMean_pos (N : ℕ) (h : ℕ → ℝ) (hp : ∀ j, 0 < h j) (j : ℕ) :
    0 < binMean N h j := by
  induction N generalizing j with
  | zero => simpa [binMean, binWeight] using hp j
  | succ N ih =>
    rw [binMean_succ]
    exact div_pos (add_pos (ih j) (ih (j+1))) (by norm_num)

theorem binMean_lower (N : ℕ) (h : ℕ → ℝ) (hl : ∀ j, h j ≤ 2 * h (j+1)) (j : ℕ) :
    binMean N h j ≤ 2 * binMean N h (j+1) := by
  induction N generalizing j with
  | zero => simpa [binMean, binWeight] using hl j
  | succ N ih =>
    rw [binMean_succ, binMean_succ]
    linarith only [ih j, ih (j+1)]

theorem binMean_upper (N : ℕ) (h : ℕ → ℝ) (hu : ∀ j, h (j+1) ≤ 2 * h j) (j : ℕ) :
    binMean N h (j+1) ≤ 2 * binMean N h j := by
  induction N generalizing j with
  | zero => simpa [binMean, binWeight] using hu j
  | succ N ih =>
    rw [binMean_succ, binMean_succ]
    linarith only [ih j, ih (j+1)]

theorem binSlope_four {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a * c ≤ b^2) (h₂ : b * d ≤ c^2) :
    ((a+b)/2) * ((c+d)/2) ≤ ((b+c)/2)^2 := by
  have h₃ : a * d ≤ b * c := by
    apply le_of_mul_le_mul_left _ hb
    calc
      b * (a*d) = a * (b*d) := by ring
      _ ≤ a * c^2 := mul_le_mul_of_nonneg_left h₂ ha.le
      _ = (a*c) * c := by ring
      _ ≤ b^2 * c := mul_le_mul_of_nonneg_right h₁ hc.le
      _ = b * (b*c) := by ring
  nlinarith only [h₁, h₂, h₃]

theorem binMean_concave (N : ℕ) (h : ℕ → ℝ) (hp : ∀ j, 0 < h j)
    (hc : ∀ j, h j * h (j+2) ≤ (h (j+1))^2) (j : ℕ) :
    binMean N h j * binMean N h (j+2) ≤ (binMean N h (j+1))^2 := by
  induction N generalizing j with
  | zero => simpa [binMean, binWeight] using hc j
  | succ N ih =>
    rw [binMean_succ, binMean_succ, binMean_succ]
    exact binSlope_four (binMean_pos N h hp j) (binMean_pos N h hp (j+1))
      (binMean_pos N h hp (j+2)) (ih j) (ih (j+1))

end QuantumCommon
