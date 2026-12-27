import SepStates

namespace CatSep

variable {k : ℕ} {j : ℝ}

theorem row_parameters (hk : 2 ≤ k) (hj : j = 1 ∨ j = 2) :
    0 < j * t k ∧ j * t k < 1 ∧ 0 < j * w k ∧ j * w k < 1 := by
  rcases hj with rfl | rfl <;>
    exact ⟨by linarith [t_pos hk], by linarith [t_small hk], by linarith [w_pos hk],
      by linarith [w_small hk]⟩

private theorem center_linear (hk : 2 ≤ k) (hj : j = 1 ∨ j = 2) :
    1 - j*w k ≤ (1-j*t k)^k := by
  rcases hj with rfl | rfl
  · simp [w]
  have f := (convexOn_pow (𝕜 := ℝ) k).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (Set.mem_Ici.mpr (sub_nonneg.mpr (t_small hk).le))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, one_pow] at f
  rw [show 1/2*1 + 1/2*(1-2*t k) = 1-t k by ring] at f
  unfold w
  linarith

theorem center_weight (hk : 2 ≤ k) (hj : j = 1 ∨ j = 2) :
    (1-j*w k)^2 ≤ (1-j*t k)^(2*k) := by
  obtain ⟨_, ht, _, hw⟩ := row_parameters hk hj
  rw [pow_mul']
  exact (sq_le_sq₀ (sub_nonneg.mpr hw.le) (pow_nonneg (sub_nonneg.mpr ht.le) _)).mpr
    (center_linear hk hj)

private theorem small_square (hk : 2 ≤ k) (hj : j = 1 ∨ j = 2) :
    (j*w k)^2 ≤ j*t k/4 := by
  have h0 : 0 ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have h := mul_le_mul_of_nonneg_left (w_le hk) h0
  have h₁ := (row_parameters hk hj).2.2.1.le
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have he : (k:ℝ)^2 * t k = 1/8 := by
    rw [t_eq]
    field_simp
  calc
    _ ≤ (j*(k*t k))^2 := (sq_le_sq₀ h₁ (h₁.trans h)).mpr h
    _ = j^2 * ((k:ℝ)^2 * t k) * t k := by ring
    _ ≤ j*t k/4 := by
      rw [he]
      rcases hj with rfl | rfl <;> linarith [t_pos hk]

private theorem tail_size (hk : 2 ≤ k) (hj : j = 1 ∨ j = 2) :
    1/2 ≤ (1-j*t k)^(2*k) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hj' : j ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
  have h : ((2*k:ℕ) : ℝ) * (j*t k) ≤ 1/2 := by
    push_cast
    rw [t_eq, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have f := one_add_mul_le_pow (a := -(j*t k))
    (by linarith [(row_parameters hk hj).2.1]) (2*k)
  rw [← sub_eq_add_neg] at f
  linarith

theorem alt_weight (hk : 2 ≤ k) (hj : j = 1 ∨ j = 2) {m : ℕ} (hm : m ≤ 2*k) :
    (j*w k)^2 ≤ j*t k * (1-j*t k)^m / 2 := by
  obtain ⟨ht, ht', _, _⟩ := row_parameters hk hj
  have h : 1/2 ≤ (1-j*t k)^m :=
    (tail_size hk hj).trans (pow_le_pow_of_le_one (sub_nonneg.mpr ht'.le)
      (sub_le_self _ ht.le) hm)
  exact (small_square hk hj).trans (by linarith [mul_le_mul_of_nonneg_left h ht.le])

end CatSep
