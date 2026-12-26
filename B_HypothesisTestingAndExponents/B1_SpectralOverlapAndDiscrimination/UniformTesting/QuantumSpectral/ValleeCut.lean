import QuantumSpectral.ValleeKernel

/-! Finite de la Vallée Poussin approximation on a circle. -/
namespace QuantumSpectral
open Finset

theorem vallee_three (f : ℕ → ℂ) (N d : ℕ) (hd : 0 < d) (R : ℝ)
    (bound : ∀ z : ℂ, ‖z‖ = R → ‖∑ j ∈ range (N+1), f j * z^j‖ ≤ 2) :
    ∃ q : ℕ → ℂ, (∀ j < d, q j = if j ≤ N then f j else 0) ∧
      (∀ j, 2*d < j → q j = 0) ∧
      ∀ z : ℂ, ‖z‖ = R → ‖∑ j ∈ range (2*d+1), q j * z^j‖ ≤ 3 := by
  obtain ⟨k,p,u,small,low,high⟩ := vallee_weights N d hd
  let q (j : ℕ) := if j ≤ N then f j * (∑ i, u i * (p i : ℂ)^j) else 0
  have vanish (j) (hj : 2*d < j) : q j = 0 := by
    unfold q
    split_ifs with le
    · rw [high j hj le, mul_zero]
    · rfl
  refine ⟨q,fun j hj => by simp [q, low j hj],vanish,fun z hz => ?_⟩
  have cut : ∑ j ∈ range (2*d+1), q j * z^j = ∑ j ∈ range (N+1), q j * z^j := by
    rcases le_total (2*d+1) (N+1) with h|h
    · refine sum_subset (range_mono h) fun j _ hn => ?_
      rw [vanish j (by rw [mem_range] at hn; omega), zero_mul]
    · symm
      refine sum_subset (range_mono h) fun j _ hn => ?_
      rw [mem_range] at hn
      simp [q, show ¬j ≤ N by omega]
  let g (i : Fin k) := ∑ j ∈ range (N+1), f j * (z * (p i : ℂ))^j
  have eq : ∑ j ∈ range (N+1), q j * z^j = ∑ i, u i * g i := by
    simp only [g, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    unfold q
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)), Finset.mul_sum,
      Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
  rw [cut,eq]
  calc
    _ ≤ ∑ i, ‖u i * g i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖u i‖ * 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound _ (by rw [norm_mul, (p i).norm_coe, mul_one, hz]))
        (norm_nonneg _)
    _ ≤ 3 := by rw [← sum_mul]; linarith

theorem vallee_cut (f : ℕ → ℂ) (N d : ℕ) (hd : 0 < d) (R : ℝ)
    (bound : ∀ z : ℂ, ‖z‖ = R → ‖∑ j ∈ range (N+1), f j * z^j‖ ≤ 2) :
    ∃ q : ℕ → ℂ, (∀ j < d, q j = if j ≤ N then f j else 0) ∧
      (∀ j, 2*d < j → q j = 0) ∧
      ∀ z : ℂ, ‖z‖ = R → ‖∑ j ∈ range (2*d+1), q j * z^j‖ ≤ 4 := by
  obtain ⟨q,l,h,b⟩ := vallee_three f N d hd R bound
  exact ⟨q,l,h,fun z hz => (b z hz).trans (by norm_num)⟩

end QuantumSpectral
