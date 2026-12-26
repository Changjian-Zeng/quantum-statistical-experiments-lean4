import QuantumCommon.BinSlope

/-! The variance under a reweighted binomial law gives a second curvature bound. -/
namespace QuantumCommon
open Finset
set_option maxHeartbeats 1100000

lemma binMoment_step (N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (N+2), binWeight (N+1) i * i * f i) =
      ((N:ℝ) + 1) / 2 * ∑ i ∈ range (N+1), binWeight N i * f (i+1) := by
  rw [sum_range_succ' _ (N+1), Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : ((N+1).choose (i+1) : ℝ) * ((i:ℝ)+1) = ((N:ℝ)+1) * (N.choose i : ℝ) := by
    have e : (N.choose (i+1) : ℝ) * ((i:ℝ)+1) = (N.choose i:ℝ) * ((N-i:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N i
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))] at e
    rw [Nat.choose_succ_succ', Nat.cast_add]
    linarith only [e]
  rw [binWeight, binWeight, Nat.cast_succ, pow_succ, div_mul_eq_mul_div, he]
  ring

lemma binMoment_variance (s : Finset ℕ) (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (i:ℝ)^2 := by
  let a := ∑ i ∈ s, w i
  let b := ∑ i ∈ s, w i * i
  have hv : 0 ≤ ∑ i ∈ s, w i * (a * i - b)^2 :=
    sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
  have e : ∀ i : ℕ, w i * (a * i - b)^2 =
      w i * (i:ℝ)^2 * a^2 - w i * i * (2*a*b) + w i * b^2 := fun i => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul] at hv
  apply le_of_mul_le_mul_left _ hs
  unfold a b at hv
  linarith only [hv]

lemma binMoment_first (N : ℕ) (h : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range (N+2), binWeight (N+1) i * h (j+i) * i) =
      ((N:ℝ)+1)/2 * binMean N h (j+1) := by
  have ht := binMoment_step N (fun i => h (j+i))
  refine Eq.trans (Eq.trans ?_ ht) ?_
  · exact sum_congr rfl fun i _ => mul_right_comm _ _ _
  · simp only [binMean, ← Nat.add_assoc, Nat.add_right_comm j 1]

lemma binMoment_second (N : ℕ) (h : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range (N+3), binWeight (N+2) i * h (j+i) * (i:ℝ)^2) =
      ((N:ℝ)+2)/2 * (((N:ℝ)+1)/2 * binMean N h (j+2) + binMean (N+1) h (j+1)) := by
  have ht := binMoment_step (N+1) (fun i => h (j+i) * i)
  calc
    _ = ∑ i ∈ range (N+3), binWeight (N+2) i * i * (h (j+i) * i) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [ht, ← binMoment_first N h (j+1)]
      simp only [Nat.cast_succ, mul_add, mul_one, ← mul_assoc, sum_add_distrib, binMean,
        ← Nat.add_assoc, Nat.add_right_comm j 1]
      ring

/-- The three consecutive averages are constrained by the first two
factorial moments of the distribution at order N+2. -/
theorem binMoment_bound (N : ℕ) (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (j : ℕ) :
    (N:ℝ) * (binMean N h (j+1))^2 ≤
      ((N:ℝ)+2) * binMean N h j * binMean N h (j+2) +
        (binMean N h j + binMean N h (j+2)) * binMean N h (j+1) := by
  have hw (i : ℕ) : 0 ≤ binWeight (N+2) i * h (j+i) := by
    exact mul_nonneg (by unfold binWeight; positivity) (hp _).le
  have hv := binMoment_variance (range (N+3)) _ hw (binMean_pos (N+2) h hp j)
  rw [binMoment_first (N+1) h j, binMoment_second N h j] at hv
  change (((↑(N+1:ℕ):ℝ)+1)/2 * binMean (N+1) h (j+1))^2 ≤
    binMean (N+2) h j * _ at hv
  rw [Nat.cast_succ, binMean_succ (N+1), binMean_succ N h (j+1), binMean_succ N h j] at hv
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (N:ℝ)+2 by positivity)
  linarith only [hv]

lemma binMoment_sharp (N : ℕ) {x y z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hl : y ≤ 2*x) (hr : y ≤ 2*z)
    (hv : (N:ℝ) * y^2 ≤ ((N:ℝ)+2)*x*z + (x+z)*y) :
    (4*(N:ℝ)/(4*N+9))^2 * y^2 ≤ x*z := by
  by_cases h : N = 0
  · subst N
    simpa using (mul_pos hx hz).le
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hs : (2*(N:ℝ)-1) * y^2 ≤ 2 * ((N:ℝ)+4) * (x*z) := by
    linarith only [hv, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  have hc : (4*(N:ℝ)/(4*N+9))^2 * (2 * ((N:ℝ)+4)) ≤ 2*(N:ℝ)-1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hn]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * ((N:ℝ)+4) by positivity)
  linarith only [hs, mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

theorem binSlope_variance (N M : ℕ) (hM : 5 ≤ M) (he : 3*M ≤ 8*N + 15)
    (t : ℝ) (ht : 0 < t) :
    BinBounds M (binH (fun k => binF N (2^k * t))) := by
  rw [binSlope_eq]
  have hp := binSlopeRaw_pos t ht
  have hl := binMean_lower N _ (binSlopeRaw_lower t ht)
  have hu := binMean_upper N _ (binSlopeRaw_upper t ht)
  have hpos := binMean_pos N _ hp
  refine ⟨hpos, hl, hu, fun j => ?_, binMean_concave N _ hp (binSlopeRaw_concave t ht)⟩
  have hq : 0 ≤ 1 - 6 / ((M:ℝ)+1) := by
    have hm : (5:ℝ) ≤ M := by exact_mod_cast hM
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [hm]
  have hq' : 1 - 6 / ((M:ℝ)+1) ≤ 4*(N:ℝ)/(4*N+9) := by
    have h : 3 * (M:ℝ) ≤ 8 * (N:ℝ) + 15 := by exact_mod_cast he
    rw [sub_div' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hq' 2) (sq_nonneg _))
  exact binMoment_sharp N (hpos j) (hpos (j+2)) (hu j) (hl (j+1)) (binMoment_bound N _ hp j)

theorem binSlope_fine (K N : ℕ) (hN : 3*K*(K-1)*(K-2) ≤ N+2)
    (t : ℝ) (ht : 0 < t) :
    BinBounds (max 5 (8*K*(K-1)*(K-2)-1)) (binH (fun k => binF N (2^k * t))) := by
  apply binSlope_variance N _ (le_max_left _ _) _ t ht
  rw [show 3*K*(K-1)*(K-2) = 3*(K*(K-1)*(K-2)) by ring] at hN
  rw [show 8*K*(K-1)*(K-2) = 8*(K*(K-1)*(K-2)) by ring]
  omega

end QuantumCommon
