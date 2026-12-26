import QuantumCommon.Core
import Mathlib.Analysis.SpecificLimits.Normed

/-! A two-dimensional geometric bound away from an initial square. -/
namespace QuantumCommon
open Filter Topology

private theorem wave_geometric_tail {R N : ℕ} {r : ℝ} (hR : R ≤ N)
    (hr : 0 ≤ r) (hlt : r < 1) :
    (∑ i ∈ Finset.Ico R N, r^i) ≤ r^R / (1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  have he := geom_sum_mul r N
  rw [← Finset.sum_range_add_sum_Ico (fun i => r^i) hR, add_mul, geom_sum_mul] at he
  linarith only [he, pow_nonneg hr N]

private theorem wave_geometric_total (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    (∑ i ∈ Finset.range N, r^i) ≤ 1 / (1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  linarith only [geom_sum_mul r N, pow_nonneg hr N]

theorem wave_geometric (f : ℕ → ℕ → ℝ) {N R : ℕ} {C r : ℝ}
    (hR : R ≤ N) (hc : 0 ≤ C) (hr : 0 ≤ r) (hlt : r < 1)
    (h : ∀ i < N, ∀ j < N, R ≤ i ∨ R ≤ j → f i j ≤ C * r^i * r^j) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j) -
      (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, f i j) ≤ 2*C*r^R/(1-r)^2 := by
  have hrect (S T : Finset ℕ) {x y : ℝ}
      (hx : ∑ i ∈ S, r^i ≤ x) (hy : ∑ j ∈ T, r^j ≤ y)
      (hf : ∀ i ∈ S, ∀ j ∈ T, f i j ≤ C * r^i * r^j) :
      (∑ i ∈ S, ∑ j ∈ T, f i j) ≤ C*x*y := by
    have h0 : 0 ≤ ∑ i ∈ S, r^i := Finset.sum_nonneg fun _ _ => pow_nonneg hr _
    have h1 : 0 ≤ ∑ j ∈ T, r^j := Finset.sum_nonneg fun _ _ => pow_nonneg hr _
    refine le_trans (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hf i hi))) ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx hc) hy h1 (mul_nonneg hc (h0.trans hx))
  have ht := wave_geometric_tail hR hr hlt
  have h₁ := hrect (Finset.Ico R N) (Finset.range N) ht (wave_geometric_total N hr hlt)
    (fun i hi j hj => h i (Finset.mem_Ico.mp hi).2 j (Finset.mem_range.mp hj)
      (.inl (Finset.mem_Ico.mp hi).1))
  have h₂ := hrect (Finset.range R) (Finset.Ico R N) (wave_geometric_total R hr hlt) ht
    (fun i hi j hj => h i ((Finset.mem_range.mp hi).trans_le hR) j (Finset.mem_Ico.mp hj).2
      (.inr (Finset.mem_Ico.mp hj).1))
  have he (i : ℕ) := Finset.sum_range_add_sum_Ico (f i) hR
  rw [← Finset.sum_range_add_sum_Ico (fun i => ∑ j ∈ Finset.range N, f i j) hR]
  have hh := Finset.sum_congr (s₁ := Finset.range R) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib] at hh
  rw [← hh, add_right_comm, add_assoc, add_sub_cancel_left]
  refine (add_le_add h₁ h₂).trans_eq ?_
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem wave_geometric_small {C r ε : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (he : 0 < ε) :
    ∃ R : ℕ, 2*C*r^R/(1-r)^2 ≤ ε := by
  have h : Tendsto (fun R : ℕ => 2*C*r^R/(1-r)^2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).const_mul (2*C)).div_const ((1-r)^2)
  obtain ⟨R,hR⟩ := (h.eventually (gt_mem_nhds he)).exists
  exact ⟨R,hR.le⟩

end QuantumCommon
