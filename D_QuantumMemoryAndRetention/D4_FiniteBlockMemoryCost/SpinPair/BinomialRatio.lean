import BinomialModel

noncomputable section
namespace BinomialRatio
open FactorialRemainder

theorem common_lower {m n : ℕ} {a : ℝ} (ha : 0 < a)
    (hm : a ≤ (m:ℝ)) (hn : a ≤ (n:ℝ)) :
    |remainder m - remainder n| ≤ 1/(8*a^3) := by
  have p : 0 < m := by exact_mod_cast ha.trans_le hm
  have q : 0 < n := by exact_mod_cast ha.trans_le hn
  apply (difference_bound p q).trans
  have s : a ≤ min (m:ℝ) (n:ℝ) := le_min hm hn
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem norm_error {h i j : ℕ} {a : ℝ} (ha : 0 < a)
    (li : a ≤ (i:ℝ)) (hi : a ≤ (h:ℝ) - i)
    (lj : a ≤ (j:ℝ)) (hj : a ≤ (h:ℝ) - j) :
    |Real.log (normFactor h i j) - logModel h i j| ≤ 1/(8*a^3) := by
  have ei : i ≤ h := by exact_mod_cast (sub_pos.mp (ha.trans_le hi)).le
  have ej : j ≤ h := by exact_mod_cast (sub_pos.mp (ha.trans_le hj)).le
  have p := common_lower ha li lj
  have q := common_lower (m := h-i) (n := h-j) ha
    (by rwa [Nat.cast_sub ei]) (by rwa [Nat.cast_sub ej])
  rw [model_gap ei ej,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add p q)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem norm_scaled {h i j : ℕ} {c N : ℝ} (hc : 0 < c) (hn : 0 < N)
    (li : c*N ≤ (i:ℝ)) (hi : c*N ≤ (h:ℝ) - i)
    (lj : c*N ≤ (j:ℝ)) (hj : c*N ≤ (h:ℝ) - j) :
    0 < normFactor h i j ∧
    |Real.log (normFactor h i j) - logModel h i j| ≤ (1/(8*c^3))/N^3 := by
  have a := mul_pos hc hn
  have ei : i ≤ h := by exact_mod_cast (sub_pos.mp (a.trans_le hi)).le
  have ej : j ≤ h := by exact_mod_cast (sub_pos.mp (a.trans_le hj)).le
  exact ⟨norm_positive ei ej, (norm_error a li hi lj hj).trans_eq (by ring)⟩

end BinomialRatio