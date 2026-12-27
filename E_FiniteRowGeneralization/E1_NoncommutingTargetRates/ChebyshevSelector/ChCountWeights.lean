import ChCountExp

namespace ChebyshevSelector
open Polynomial Real Finset

variable {m K N : ℕ} {r b η : ℝ} {w : ℝ[X]}

scoped notation "CountPlus" => (fun (N : ℕ) (b η : ℝ) (w : ℝ[X]) =>
  Polynomial.C ((2*(N:ℝ))⁻¹) * (1 - Polynomial.C (N * Real.exp b / η) * w))
scoped notation "CountMinus" => (fun (N : ℕ) (b η : ℝ) (w : ℝ[X]) =>
  Polynomial.C ((2*(N:ℝ))⁻¹) * (1 + Polynomial.C (N * Real.exp b / η) * w))
scoped notation "CountRest" => (fun (N : ℕ) => ite (N = 0) (1 : ℝ[X]) 0)

theorem count_deg (N : ℕ) (b η : ℝ) (w : ℝ[X]) :
    (CountPlus N b η w).natDegree ≤ w.natDegree ∧
    (CountMinus N b η w).natDegree ≤ w.natDegree := by
  constructor
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (by simp) (natDegree_C_mul_le _ _)))
  exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _)))

theorem count_pos (hK : 0 < K) (hm : K ≤ m) (hN : N ≤ 3^K)
    (hb : b ≤ K) (hr : r ≤ 1)
    (hw : ∀ t : ℝ, K ≤ t → t ≤ m → |w.eval t| ≤ 2 * exp (-19 * K * ScaleLog m K)) :
    ∀ t ∈ Set.Icc (K:ℝ) m,
    0 ≤ (CountPlus N b (exp (-r * K / 8)) w).eval t ∧
    0 ≤ (CountMinus N b (exp (-r * K / 8)) w).eval t := by
  intro t ht
  obtain ⟨hl,hu⟩ := abs_le.mp (count_ratio hK hm hN hb hr (hw t ht.1 ht.2))
  simp only [eval_mul,eval_C,eval_add,eval_sub,eval_one]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu),
    mul_nonneg (by positivity) (by linarith only [hl])⟩

theorem count_weight_sum (N : ℕ) (b η : ℝ) (w : ℝ[X]) :
    CountPlus N b η w + CountMinus N b η w = C (N:ℝ)⁻¹ := by
  rw [← mul_add,sub_add_add_cancel,← map_one C,← map_add,← map_mul]
  congr 1
  rw [← one_add_one_eq_two, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]

theorem count_weights {D : Type*} (s : Finset D) (b η : ℝ) (w : D → ℝ[X]) :
    CountRest s.card + ∑ i ∈ s,
      (CountPlus s.card b η (w i) + CountMinus s.card b η (w i)) = 1 := by
  by_cases hs : s.card = 0
  · simp [card_eq_zero.mp hs]
  simp only [ite_eq_right hs,zero_add,count_weight_sum,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  rw [← C_mul',← map_mul,mul_inv_cancel₀ (by exact_mod_cast hs),map_one]

end ChebyshevSelector
