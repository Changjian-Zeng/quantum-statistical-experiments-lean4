import QuantumCommon.GapPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite averages of phases and their even powers. -/
noncomputable section
namespace QuantumCommon

def gapDirichlet (N : ℕ) (x : ℝ) : ℂ :=
  (∑ a ∈ Finset.range N, gapPhase ((a : ℝ) * x)) / (N : ℂ)

def gapSmooth (N p : ℕ) (x : ℝ) : ℝ := ‖gapDirichlet N x‖ ^ (2*p)

variable {N R : ℕ} {x h : ℝ}

private theorem dirichlet_pow (x : ℝ) (a : ℕ) :
    gapPhase ((a : ℝ) * x) = (gapPhase x)^a := by
  rw [gapPhase, gapPhase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    Complex.exp_nat_mul]

private theorem dirichlet_sum_norm (x : ℝ) (a : ℕ) :
    ‖∑ j ∈ Finset.range a, gapPhase x ^ j‖ ≤ (a : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, phase_norm]

private theorem dirichlet_norm_eq (N : ℕ) (x : ℝ) :
    ‖gapDirichlet N x‖ = ‖∑ j ∈ Finset.range N, gapPhase x ^ j‖ / (N : ℝ) := by
  simp only [gapDirichlet, dirichlet_pow, norm_div, Complex.norm_natCast]

theorem gap_dirichlet_norm (hN : 0 < N) (x : ℝ) : ‖gapDirichlet N x‖ ≤ 1 := by
  rw [dirichlet_norm_eq, div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))]
  exact dirichlet_sum_norm x N

theorem gap_dirichlet_near (hN : 0 < N) (hx : ‖1 - gapPhase x‖ ≤ 1 / (N : ℝ)) :
    1 / 2 ≤ ‖gapDirichlet N x‖ := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [dirichlet_norm_eq, le_div_iff₀ hNp]
  have h (a : ℕ) (ha : a ∈ Finset.range N) : 1 / 2 ≤ (gapPhase x ^ a).re := by
    have hs : ‖gapPhase x ^ a - 1‖ ≤ 1 := by
      rw [← geom_sum_mul, norm_mul, norm_sub_rev (gapPhase x)]
      have ha' : (a : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp ha).le
      calc
        _ ≤ (N : ℝ) * (1 / N) :=
          mul_le_mul ((dirichlet_sum_norm x a).trans ha') hx (norm_nonneg _) hNp.le
        _ = 1 := by field_simp
    have he : ‖gapPhase x ^ a - 1‖ ^ 2 = 1 + 1 - 2 * (gapPhase x ^ a).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        norm_pow, phase_norm, one_pow, one_pow, Complex.normSq_one, map_one, mul_one]
    nlinarith [norm_nonneg (gapPhase x ^ a - 1)]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  convert Finset.sum_le_sum h using 1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem gap_dirichlet_far (hN : 0 < N) (hh : 0 < h) (hx : h ≤ ‖1 - gapPhase x‖) :
    ‖gapDirichlet N x‖ ≤ 2 / ((N : ℝ) * h) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [dirichlet_norm_eq, div_le_div_iff₀ hNp (mul_pos hNp hh)]
  rw [norm_sub_rev] at hx
  calc
    _ ≤ ‖∑ j ∈ Finset.range N, gapPhase x ^ j‖ * ((N : ℝ) * ‖gapPhase x - 1‖) := by gcongr
    _ = ‖gapPhase x ^ N - 1‖ * (N : ℝ) := by
      rw [← geom_sum_mul, norm_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hNp.le
      exact (norm_sub_le _ _).trans (by rw [norm_pow, phase_norm, one_pow, norm_one]; norm_num)

theorem gap_dirichlet_quarter (hR : 0 < R) (hN : N = 32 * R)
    (hx : 1 / (4 * (R : ℝ)) ≤ ‖1 - gapPhase x‖) :
    ‖gapDirichlet N x‖ ≤ 1 / 4 := by
  subst N
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  refine le_trans (gap_dirichlet_far (by positivity) (by positivity) hx) ?_
  push_cast
  field_simp
  norm_num

private theorem dirichlet_chord (t : ℝ) : ‖1 - gapPhase t‖ ≤ |t| := by
  have h : ‖gapPhase t - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      phase_norm, Complex.normSq_one, map_one, mul_one, gapPhase, Complex.exp_ofReal_mul_I_re]
    have hc := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t / 2)) 2
  rw [sq_abs,sq_abs] at hh
  rw [norm_sub_rev]
  nlinarith [abs_nonneg t, sq_abs t]

theorem gap_dirichlet_move {φ τ y H : ℝ} (hR : 0 < R) (ht : 0 ≤ τ)
    (hH : τ * H ≤ 1 / (4 * (R : ℝ))) (hx : |x-y| < H)
    (hy : 1 / (2 * (R : ℝ)) ≤ ‖1 - gapPhase (φ - τ*y)‖) :
    1 / (4 * (R : ℝ)) ≤ ‖1 - gapPhase (φ - τ*x)‖ := by
  have he : gapPhase (φ - τ*x) - gapPhase (φ - τ*y) =
      (1 - gapPhase (τ*(x-y))) * gapPhase (φ - τ*x) := by
    rw [sub_mul, one_mul]
    unfold gapPhase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show τ*(x-y) + (φ - τ*x) = φ - τ*y by ring]
  have h := norm_sub_norm_le (1 - gapPhase (φ - τ*y)) (1 - gapPhase (φ - τ*x))
  rw [sub_sub_sub_cancel_left, he, norm_mul, phase_norm, mul_one] at h
  have hc := dirichlet_chord (τ*(x-y))
  rw [abs_mul, abs_of_nonneg ht] at hc
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have h2 : 1 / (2 * (R : ℝ)) = 2 * (1 / (4 * (R : ℝ))) := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left hx.le ht]

theorem gap_dirichlet_shift {φ B H y : ℝ} (hR : 0 < R) (hN : N = 32*R)
    (hB : H ≤ B) (hx : |x-y| < H)
    (hy : 1 / (2 * (R : ℝ)) ≤ ‖1 - gapPhase (φ - 1/((N : ℝ)*B)*y)‖) :
    1 / (4 * (R : ℝ)) ≤ ‖1 - gapPhase (φ - 1/((N : ℝ)*B)*x)‖ := by
  subst N
  have hBp : 0 < B := (lt_of_le_of_lt (abs_nonneg _) hx).trans_le hB
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  refine gap_dirichlet_move hR (by positivity) ?_ hx hy
  push_cast
  field_simp
  linarith

end QuantumCommon
