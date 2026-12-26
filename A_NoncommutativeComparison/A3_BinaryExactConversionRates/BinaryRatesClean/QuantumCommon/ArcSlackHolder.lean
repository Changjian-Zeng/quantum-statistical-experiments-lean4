import UseExchange
import Mathlib.Analysis.SpecificLimits.Normed

/-! An auxiliary polynomial factor in repeated power comparisons
does not affect the resulting order. -/
namespace QuantumCommon
open Filter Topology
set_option maxHeartbeats 700000

theorem arcSlackHolder {ι : Type} [Fintype ι] {s a D X Y : ℝ} {b x y : ι → ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hb : ∀ i, 0 < b i)
    (hd : 1 ≤ D) (hc : (Fintype.card ι : ℝ) ≤ D) (hY : 0 ≤ Y)
    (hy : ∀ i, y i ≤ b i ^ s * Y) (hx : ∀ i, x i ≤ (D*a/b i)^s * y i)
    (hl : X*a^s / D^2 ≤ ∑ i, x i) : X ≤ D^4 * Y := by
  have hp := zero_lt_one.trans_le hd
  have hu : D ^ s ≤ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd hs.2
  have hi (i : ι) : x i ≤ D*(a^s*Y) := by
    have h₀ := hb i
    calc
      _ ≤ (D*a/b i)^s * (b i^s*Y) :=
        (hx i).trans (mul_le_mul_of_nonneg_left (hy i) (by positivity))
      _ = D^s*(a^s*Y) := by
        rw [← mul_assoc,← Real.mul_rpow (by positivity) h₀.le,div_mul_cancel₀ _ h₀.ne',
          Real.mul_rpow hp.le ha.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
  have ht : X*a^s / D^2 ≤ D*(D*(a^s*Y)) := calc
    _ ≤ ∑ _ : ι, D*(a^s*Y) := hl.trans (Finset.sum_le_sum fun i _ => hi i)
    _ = (Fintype.card ι : ℝ) * (D*(a^s*Y)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos ha s)).mp
  exact ((div_le_iff₀ (pow_pos hp 2)).mp ht).trans_eq (by ring)

theorem arcSlackHolder_limit {X Y : ℝ} {k : ℕ} (hY : 0 ≤ Y)
    (h : ∀ n : ℕ, 0 < n → X^n ≤ (((n:ℝ)+1)^k)^4 * Y^n) : X ≤ Y := by
  by_contra! he
  have hX := hY.trans_lt he
  have hr : Y/X < 1 := (div_lt_one hX).mpr he
  have hl := tendsto_pow_const_mul_const_pow_of_lt_one (k*4) (div_nonneg hY hX.le) hr
  have ht := (tendsto_const_nhds (x := (2:ℝ)^(k*4))).mul hl
  rw [mul_zero] at ht
  obtain ⟨n,hn,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : ((n:ℝ)+1)^(k*4) ≤ (2*n:ℝ)^(k*4) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at hb
  have hf := h n hn
  rw [← pow_mul] at hf
  have hg := hf.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hY n))
  rw [← mul_assoc,div_pow,← mul_div_assoc] at hm
  exact ((div_lt_one (pow_pos hX n)).mp hm).not_ge hg

end QuantumCommon
