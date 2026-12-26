import QuantumSpectral.LimitFormula
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! A geometric majorant for the normalized coefficients in a trace-slice separator. -/
namespace QuantumSpectral
open Filter Finset
open scoped Topology

private theorem slice_geom {s : ℝ} (hs : 0 ≤ s) (hu : s < 1) (n : ℕ) :
    ∑ i ∈ range n, s^i ≤ 1/(1-s) := by
  rw [le_div_iff₀ (sub_pos.mpr hu), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hs n)

private theorem slice_majorant (k : ℕ) {c t B : ℝ} (hc : 0 < c) (hct : c < t)
    (hB : 0 < B) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ 1/(1-s) = ((k : ℝ)+1)/(1-c/t) ∧
      ∀ j : ℕ, (B * ((j : ℝ)+1)^k * c^j) / t^j ≤ B * (1/(1-s))^k * s^j := by
  have ht := hc.trans hct
  have hx := div_pos hc ht
  have hu := (div_lt_one ht).mpr hct
  let a := (1-c/t)/((k : ℝ)+1)
  have hk : 0 < (k : ℝ)+1 := by positivity
  have ha : 0 < a := div_pos (sub_pos.mpr hu) hk
  have ha1 : a ≤ 1 := (div_le_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have he : ((k : ℝ)+1)*a = 1-c/t := by
    unfold a
    field_simp
  let s := 1-a
  have hs : 0 ≤ s := sub_nonneg.mpr ha1
  have hs1 : s < 1 := sub_lt_self _ ha
  have hpow : c/t ≤ s^(k+1) := by
    have h := one_add_mul_le_pow (show -(2:ℝ) ≤ -a by linarith) (k+1)
    rw [Nat.cast_add,Nat.cast_one,mul_neg,he,show (1:ℝ) + -a = s by rfl] at h
    linarith
  refine ⟨s,hs,hs1,?_,fun j => ?_⟩
  · unfold s
    rw [sub_sub_cancel,one_div]
    simp [a]
  have hj : ((j : ℝ)+1)*s^j ≤ 1/(1-s) := by
    calc
      _ = ∑ _i ∈ range (j+1), s^j := by simp
      _ ≤ ∑ i ∈ range (j+1), s^i := by
        apply sum_le_sum
        intro i hi
        exact pow_le_pow_of_le_one hs hs1.le (Nat.le_of_lt_succ (mem_range.mp hi))
      _ ≤ _ := slice_geom hs hs1 _
  calc
    _ = B * ((j : ℝ)+1)^k * (c/t)^j := by rw [div_pow,mul_div_assoc]
    _ ≤ B * ((j : ℝ)+1)^k * (s^(k+1))^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hpow j) (by positivity)
    _ = B * (((j : ℝ)+1)*s^j)^k * s^j := by
      rw [← pow_mul, Nat.mul_comm (k+1) j, pow_mul, pow_succ, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj k) hB.le)
      (pow_nonneg hs j)

theorem sliceSeries_tendsto (k : ℕ) {c t B : ℝ} (hc : 0 < c) (hct : c < t) (hB : 0 < B) :
    Tendsto (fun j : ℕ => (B * ((j : ℝ) + 1)^k * c^j) / t^j) atTop (𝓝 0) := by
  obtain ⟨s,hs,hu,_,h⟩ := slice_majorant k hc hct hB
  have ht := hc.trans hct
  have td := (tendsto_const_nhds (x := B * (1/(1-s))^k)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one hs hu)
  rw [mul_zero] at td
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds td
    (fun j => by dsimp; positivity) h

theorem sliceSeries_bound (k : ℕ) {c t B : ℝ} (hc : 0 < c) (hct : c < t) (hB : 0 < B)
    (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (B * ((j : ℝ) + 1)^k * c^j) / t^j ≤
      B * (((k : ℝ) + 1) / (1 - c/t))^(k+1) := by
  obtain ⟨s,hs,hu,he,h⟩ := slice_majorant k hc hct hB
  have hp := sub_pos.mpr hu
  calc
    _ ≤ ∑ j ∈ range (n+1), B * (1/(1-s))^k * s^j := sum_le_sum fun j _ => h j
    _ = B * (1/(1-s))^k * ∑ j ∈ range (n+1), s^j := by rw [mul_sum]
    _ ≤ B * (1/(1-s))^k * (1/(1-s)) :=
      mul_le_mul_of_nonneg_left (slice_geom hs hu _) (by positivity)
    _ = _ := by rw [he,pow_succ,mul_assoc]

end QuantumSpectral

#print axioms QuantumSpectral.sliceSeries_tendsto
#print axioms QuantumSpectral.sliceSeries_bound
