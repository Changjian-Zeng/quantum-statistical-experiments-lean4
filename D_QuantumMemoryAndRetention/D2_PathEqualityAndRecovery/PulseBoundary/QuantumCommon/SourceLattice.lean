import QuantumCommon.WaveDecay

/-! The discrete two-sided exponential kernel on an arbitrary finite lattice. -/
namespace QuantumCommon
open Real

private theorem source_series (S : Finset ℕ) {B : ℝ} (hB : 0 < B) :
    (∑ i ∈ S, Real.exp (-(1/B)) ^ i) ≤ 1 + B := by
  let q := Real.exp (-(1/B))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hs : S ⊆ Finset.range (S.sup id + 1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => q^i)
    hs (fun i _ _ => (pow_pos hq i).le)) ?_
  have hl : q * (1+B) ≤ B := by
    rw [show q = (Real.exp (1/B))⁻¹ by rw [← Real.exp_neg], inv_mul_le_iff₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/B)) hB.le
    rwa [add_mul, div_mul_cancel₀ _ hB.ne', one_mul] at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hq')
  linarith only [geom_sum_mul q (S.sup id+1), (pow_pos hq (S.sup id+1)).le, hl]

private theorem source_one_side (S : Finset ℕ) (z : ℝ) {B : ℝ} (hB : 0 < B)
    (h : (∀ i ∈ S, (i:ℝ) ≤ z) ∨ (∀ i ∈ S, z < (i:ℝ))) :
    (∑ i ∈ S, Real.exp (-|(i:ℝ)-z|/B)) ≤ 1+B := by
  let f := fun i : ℕ => ⌊|(i:ℝ)-z|⌋₊
  have hlt {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : f i ≠ f j := by
    have he : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    intro heq
    have h₁ : (f i:ℝ) ≤ |(i:ℝ)-z| := Nat.floor_le (abs_nonneg _)
    have h₂ : (f j:ℝ) ≤ |(j:ℝ)-z| := Nat.floor_le (abs_nonneg _)
    have h₃ : |(i:ℝ)-z| < (f i:ℝ)+1 := Nat.lt_floor_add_one _
    have h₄ : |(j:ℝ)-z| < (f j:ℝ)+1 := Nat.lt_floor_add_one _
    rw [heq] at h₁ h₃
    rcases h with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (h j hj))] at h₂
      rw [abs_of_nonpos (sub_nonpos.mpr (h i hi))] at h₃
      linarith only [h₂,h₃,he]
    · rw [abs_of_pos (sub_pos.mpr (h i hi))] at h₁
      rw [abs_of_pos (sub_pos.mpr (h j hj))] at h₄
      linarith only [h₁,h₄,he]
  have hin : Set.InjOn f S := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (hlt hi hj hh hij).elim
    · exact hh
    · exact (hlt hj hi hh hij.symm).elim
  have hs := source_series (S.image f) hB
  rw [Finset.sum_image hin] at hs
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hs
  rw [← Real.exp_nat_mul, Real.exp_le_exp,
    show (f i:ℝ) * -(1/B) = -(f i:ℝ)/B by ring]
  exact div_le_div_of_nonneg_right (neg_le_neg (Nat.floor_le (abs_nonneg _))) hB.le

theorem source_lattice (S : Finset ℕ) (z : ℝ) {B : ℝ} (hB : 0 < B) :
    (∑ i ∈ S, Real.exp (-|(i:ℝ)-z|/B)) ≤ 2*(1+B) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => (i:ℝ) ≤ z), two_mul]
  exact add_le_add (source_one_side _ z hB (.inl fun _ h => (Finset.mem_filter.mp h).2))
    (source_one_side _ z hB (.inr fun _ h => not_le.mp (Finset.mem_filter.mp h).2))

end QuantumCommon
