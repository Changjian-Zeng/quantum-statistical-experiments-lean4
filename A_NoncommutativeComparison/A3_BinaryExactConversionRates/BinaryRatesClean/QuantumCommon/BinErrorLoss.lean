import QuantumCommon.BinBase

/-! Omitting the one-step index shift fails even for two scalar probability laws. -/
noncomputable section
namespace QuantumCommon
open Finset
set_option maxHeartbeats 900000

/-- The first law places 11/12 and 1/12 at 2 and 4.
    The second places equal masses at 1 and 3. -/
def binLossGap (f : ℕ → ℝ) : ℝ :=
  (11/12) * f 2 + (1/12) * f 4 - ((1/2) * f 1 + (1/2) * f 3)

theorem binLossGap_mass : binLossGap (fun _ => 1) = 0 := by
  norm_num [binLossGap]

theorem binLossGap_sum (z : ℝ) :
    binLossGap (binSum z) = z * (2-z) * (3-z) / 12 := by
  norm_num [binLossGap, binSum, sum_range_succ]
  ring

theorem binLossGap_interval (z : ℝ) (hl : 1/2 ≤ z) (hu : z ≤ 2) :
    0 ≤ binLossGap (binSum z) := by
  rw [binLossGap_sum]
  have hz : 0 ≤ z := by linarith
  have ha : 0 ≤ 2-z := by linarith
  have hb : 0 ≤ 3-z := by linarith
  positivity

/-- An exact identity gives the sign without taking derivatives. -/
theorem binLossGap_formula (x : ℝ) (hx : 0 < x) :
    binLossGap (fun k => binG (2^k * x)) =
      2*x^2*(40*x-1) / ((1+2*x)*(1+4*x)*(1+8*x)*(1+16*x)) := by
  norm_num [binLossGap, binG]
  field_simp
  ring

theorem binLossGap_neg (x : ℝ) (hx : 0 < x) (hs : 40*x < 1) :
    binLossGap (fun k => binG (2^k * x)) < 0 := by
  rw [binLossGap_formula x hx]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hs))
    (by positivity)

variable {I : Type} [Fintype I]

def binLossTable (w s : I → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i, w i * binG (2^k * (s i * t))

theorem binLossGap_table (w s : I → ℝ) (t : ℝ) :
    binLossGap (binLossTable w s t) =
      ∑ i, w i * binLossGap (fun k => binG (2^k * (s i * t))) := by
  unfold binLossGap binLossTable
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Nonnegative multipliers may include zeros as long as one term is active. -/
theorem binLossGap_reverse (w s : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hne : ∃ i, 0 < w i ∧ 0 < s i) :
    0 < 1 / (40 * ∑ i, s i) ∧ ∀ t : ℝ, 0 < t → t < 1 / (40 * ∑ i, s i) →
      binLossGap (binLossTable w s t) < 0 := by
  obtain ⟨a, ha, hsa⟩ := hne
  have hle (i : I) : s i ≤ ∑ j, s j :=
    single_le_sum (f := s) (fun j _ => hs j) (mem_univ i)
  have hp : 0 < ∑ i, s i := hsa.trans_le (hle a)
  refine ⟨by positivity, ?_⟩
  intro t ht hu
  have hm := (lt_div_iff₀ (by positivity)).mp hu
  have hneg (i : I) (hi : 0 < s i) :
      binLossGap (fun k => binG (2^k * (s i * t))) < 0 := by
    apply binLossGap_neg _ (mul_pos hi ht)
    linarith only [mul_le_mul_of_nonneg_right (hle i) ht.le, hm]
  rw [binLossGap_table]
  apply sum_neg'
  · intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hw i)
    rcases (hs i).eq_or_lt with e | e
    · simp [← e, binLossGap, binG]
    · exact (hneg i e).le
  · exact ⟨a, mem_univ a, mul_neg_of_pos_of_neg ha (hneg a hsa)⟩

/-- Every finite list of real shifts with nonnegative weights of positive total
    fails on an entire interval of small positive thresholds for the same pair. -/
theorem binLoss_counterexample (w r : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (htot : 0 < ∑ i, w i) :
    (∀ z : ℝ, 1/2 ≤ z → z ≤ 2 → 0 ≤ binLossGap (binSum z)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      binLossGap (binLossTable w (fun i => (2:ℝ) ^ r i) t) < 0 := by
  have hs (i : I) : 0 < (2:ℝ) ^ r i := Real.rpow_pos_of_pos (by norm_num) _
  have hne : ∃ i, 0 < w i := by
    by_contra! h
    exact htot.not_ge (sum_nonpos (fun i _ => h i))
  obtain ⟨i, hi⟩ := hne
  exact ⟨binLossGap_interval, _, binLossGap_reverse w _ hw
    (fun j => (hs j).le) ⟨i, hi, hs i⟩⟩

end QuantumCommon
