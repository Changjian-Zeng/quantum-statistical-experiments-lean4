import QuantumCommon.GapFilter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Uniform approximation on a finite union of windows. -/
namespace QuantumCommon

/-- The entire omitted tail is exponentially small in the truncation order. -/
theorem gap_major_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 64) :
    ‖1 - gapMajor m z‖ ≤ (1 / 4 : ℝ)^m := by
  let f := fun r : ℕ => (Nat.choose (2*m) r : ℂ) * z^r * (1-z)^(2*m-r)
  have he : ∑ r ∈ Finset.range (2*m+1), f r = 1 := by
    calc
      _ = (z + (1-z))^(2*m) := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun _ _ => by unfold f; ring
      _ = 1 := by rw [add_sub_cancel,one_pow]
  have hs : Finset.range m ⊆ Finset.range (2*m+1) := Finset.range_mono (by omega)
  have ht : 1 - gapMajor m z = ∑ r ∈ Finset.range (2*m+1) \ Finset.range m, f r := by
    rw [Finset.sum_sdiff_eq_sub hs,he]
    rfl
  have h1 : ‖1 - z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h2 (r : ℕ) (hr : m ≤ r) :
      ‖f r‖ ≤ (Nat.choose (2*m) r : ℝ) * (1/64)^m * 2^(2*m) := by
    have h0 : ‖z‖ ^ r ≤ (1/64)^m :=
      (pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hr).trans
        (pow_le_pow_left₀ (norm_nonneg _) hz _)
    have hh : ‖1-z‖ ^ (2*m-r) ≤ (2:ℝ) ^ (2*m) :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    simp only [f,norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h0 (by positivity)) hh
      (by positivity) (by positivity)
  rw [ht]
  calc
    _ ≤ ∑ r ∈ Finset.range (2*m+1) \ Finset.range m, ‖f r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (2*m+1) \ Finset.range m,
        (Nat.choose (2*m) r : ℝ) * (1/64)^m * 2^(2*m) := by
      exact Finset.sum_le_sum fun r hr => h2 r (le_of_not_gt
        (fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_range.mpr h)))
    _ ≤ ∑ r ∈ Finset.range (2*m+1), (Nat.choose (2*m) r : ℝ) * (1/64)^m * 2^(2*m) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul, ← Nat.cast_sum,Nat.sum_range_choose,
        Nat.cast_pow,Nat.cast_ofNat,pow_mul, ← mul_pow, ← mul_pow]
      norm_num

theorem gap_major {m : ℕ} {z : ℂ} (hm : 0 < m) (hz : ‖z‖ ≤ 1 / 64) :
    ‖1 - gapMajor m z‖ ≤ 1 / 2 := by
  refine (gap_major_tail m hz).trans ?_
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
    (show 1 ≤ m from hm)
  exact h.trans (by norm_num)

private theorem residual_chord (t : ℝ) : ‖1 - gapPhase t‖ ≤ |t| := by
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

private theorem residual_prod (S : Finset ℝ) (u x : ℝ) :
    ‖∏ y ∈ S, (1 - gapPhase (u * (x - y)))‖ ≤ (2:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h : ‖1 - gapPhase (u * (x - a))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one,phase_norm]; norm_num)
    rw [Finset.prod_insert ha, norm_mul, Finset.card_insert_of_notMem ha,pow_succ']
    exact mul_le_mul h ih (norm_nonneg _) (by norm_num)

/-- A single near center suffices. No separation of the other centers is needed. -/
theorem gap_residual {k : ℕ} {u H x : ℝ} {S : Finset ℝ}
    (hu : 0 ≤ u) (hH : 0 ≤ H) (hc : S.card ≤ k)
    (hw : (2 : ℝ)^k * u * H ≤ 1/64) (hx : ∃ y ∈ S, |x-y| < H) :
    ‖gapResidual u S x‖ ≤ 1/64 := by
  obtain ⟨y,hy,hxy⟩ := hx
  have hn : ‖1 - gapPhase (u * (x - y))‖ ≤ u * H := by
    apply (residual_chord _).trans
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hxy.le hu
  rw [gapResidual, ← Finset.prod_erase_mul _ _ hy,norm_mul]
  rw [mul_assoc, mul_comm ((2:ℝ)^k)] at hw
  rw [mul_comm]
  exact (mul_le_mul hn ((residual_prod _ u x).trans
    (pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le.trans hc)))
      (norm_nonneg _) (mul_nonneg hu hH)).trans hw

end QuantumCommon
