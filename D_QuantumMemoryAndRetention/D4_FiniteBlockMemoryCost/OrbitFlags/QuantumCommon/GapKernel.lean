import QuantumCommon.GapPhase
import Mathlib.Analysis.Real.Pi.Bounds

/-! A finite trigonometric kernel for bounding mass in an interval. -/
noncomputable section
namespace QuantumCommon

variable {I J : Type} [Fintype I] {p : J → I → ℝ} {x : I → ℝ}
    {H u : ℝ} {N : ℕ}

private def kernelSum (N : ℕ) (u y : ℝ) : ℂ :=
  ∑ a ∈ Finset.range N, gapPhase ((a : ℝ) * u * y)

private theorem kernel_phase_add (x y : ℝ) :
    gapPhase x * gapPhase y = gapPhase (x+y) := by
  rw [gapPhase,gapPhase,gapPhase,← Complex.exp_add,Complex.ofReal_add,add_mul]

private theorem kernel_phase_star (x : ℝ) :
    star (gapPhase x) = gapPhase (-x) := by
  have hx : gapPhase x ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hx
  rw [kernel_phase_add,add_neg_cancel,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,phase_norm]
  simp [gapPhase]

private theorem kernel_phase_re (x : ℝ) (hx : |x| ≤ 1) : 1 / 2 ≤ (gapPhase x).re := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
    (show |x| ≤ Real.pi / 3 by linarith [Real.pi_gt_three])
  rw [Real.cos_pi_div_three,Real.cos_abs] at h
  simpa [gapPhase, Complex.exp_re] using h

private theorem kernel_near (hH : 0 ≤ H) (hu : 0 ≤ u) (hw : (N:ℝ) * u * H ≤ 1)
    (z : ℝ) (hz : |z| < H) :
    (N:ℝ)^2 / 4 ≤ ‖kernelSum N u z‖ ^ 2 := by
  have h : (N:ℝ) / 2 ≤ (kernelSum N u z).re := by
    rw [kernelSum, Complex.re_sum]
    calc
      _ = ∑ _a ∈ Finset.range N, (1 / 2 : ℝ) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        apply kernel_phase_re
        rw [abs_mul,abs_of_nonneg (show 0 ≤ (a:ℝ) * u by positivity)]
        have hN : (a:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Finset.mem_range.mp ha).le
        exact (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hu) hH).trans hw)
  have he := h.trans (Complex.re_le_norm _)
  calc
    _ = ((N:ℝ) / 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he 2


private theorem kernel_square (N : ℕ) (u x y : ℝ) :
    ‖kernelSum N u (x-y)‖ ^ 2 = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      (gapPhase (-(((a:ℝ) - b) * u) * y) * gapPhase (((a:ℝ) - b) * u * x)).re := by
  have he := congrArg Complex.re (Complex.mul_conj (kernelSum N u (x-y)))
  simp only [Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
  rw [← he, ← Complex.star_def]
  simp only [kernelSum,star_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [kernel_phase_star,kernel_phase_add,kernel_phase_add]
  congr 2
  ring

private theorem kernel_frequency (p : J → I → ℝ) (x : I → ℝ) (j : J) (t y : ℝ) :
    ∑ i, p j i * (gapPhase (-t * y) * gapPhase (t * x i)).re ≤ ‖probeChar p x t j‖ := by
  calc
    _ = (gapPhase (-t * y) * probeChar p x t j).re := by
      rw [probeChar,Finset.mul_sum,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm]
      simp [Complex.mul_re]
    _ ≤ _ := (Complex.re_le_norm _).trans_eq (by rw [norm_mul,phase_norm,one_mul])

/-- A single interval is controlled by differences of finitely many
frequencies. The estimate allows a zero measure and an empty grid. -/
theorem gap_kernel (hp : ∀ j i, 0 ≤ p j i) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (hw : (N:ℝ) * u * H ≤ 1) (j : J) (y : ℝ) :
    ((N : ℝ)^2 / 4) * (∑ i ∈ Finset.univ.filter (fun i => |x i - y| < H), p j i) ≤
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        ‖probeChar p x (((a:ℝ) - (b:ℝ)) * u) j‖ := by
  calc
    _ ≤ ∑ i, p j i * ‖kernelSum N u (x i - y)‖ ^ 2 := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      split
      · rename_i hi
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (kernel_near hH hu hw _ hi) (hp j i)
      · rw [mul_zero]
        exact mul_nonneg (hp j i) (sq_nonneg _)
    _ ≤ _ := by
      simp only [kernel_square,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun _ _ => kernel_frequency p x j _ y

end QuantumCommon

