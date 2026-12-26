import QuantumCommon.EdgeMin
import QuantumCommon.EdgeTilt
import QuantumCommon.WordLower
import QuantumCommon.RootLimit

/-! The overlap exponent for two finite measures with common support.
Individual zero weights are allowed, and the measures may have unequal
total masses. A minimizing parameter is chosen before the sequence. -/
namespace QuantumCommon
open Filter Real
variable {I : Type} [Fintype I] {p d : I → ℝ}

theorem edge_overlap_limit (hp : ∀ i, 0 ≤ p i) (hn : ∃ i, 0 < p i) (hd : ∀ i, 0 < d i) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, (∀ t ∈ Set.Icc (0:ℝ) 1, pressure p d s ≤ pressure p d t) ∧
      0 < pressure p d s ∧
      ∀ a : ℕ → ℝ, (∀ n, overlap p d n ≤ a n ∧ a n ≤ 2 * overlap p d n) →
        Tendsto (fun n : ℕ => (a n) ^ (1 / (n:ℝ))) atTop (nhds (pressure p d s)) := by
  obtain ⟨s, hs, hmin, h₀, h₁⟩ := edge_pressure_min p d
  obtain ⟨j, hj⟩ := hn
  have hP : 0 < pressure p d s :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
      ⟨j,Finset.mem_univ j,mul_pos hj (Real.exp_pos _)⟩
  refine ⟨s,hs,hmin,hP,?_⟩
  let r := fun i => p i * Real.exp (s * Real.log (d i)) / pressure p d s
  let μ := ∑ i, r i * Real.log (d i)
  let f := fun i => Real.log (d i) - μ
  have hr : ∑ i, r i = 1 := by
    unfold r
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have hz : ∑ i, r i * f i = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, one_mul]
    exact sub_self μ
  have hrp : ∀ i, 0 ≤ r i := fun i =>
    div_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) hP.le
  have hm : μ = (∑ i, p i * Real.exp (s * Real.log (d i)) * Real.log (d i)) /
      pressure p d s := by
    simp only [μ, r, div_mul_eq_mul_div, ← Finset.sum_div]
  have hμ₀ : s * μ ≤ 0 := by
    rw [hm, ← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg h₀ hP.le
  have hμ₁ : 0 ≤ (1-s) * μ := by
    rw [hm, ← mul_div_assoc]
    exact div_nonneg h₁ hP.le
  have tilt := edge_tilt_bounds hp hd hs hP hμ₀ hμ₁
  intro a hsand
  have hu : ∀ n : ℕ, a n ≤ 2 * pressure p d s ^ n := fun n =>
    (hsand n).2.trans (mul_le_mul_of_nonneg_left (tilt n).2 (by norm_num))
  have hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      pressure p d s ^ n * Real.exp (-(ε*n)) ≤ a n := by
    intro ε he
    let V := ∑ i, r i * (f i)^2
    obtain ⟨N,hN⟩ := exists_nat_gt (V / ε^2)
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hV := (div_lt_iff₀ (sq_pos_of_pos he)).mp (hN.trans (Nat.cast_lt.mpr hn))
    have ht : (n:ℝ) * V ≤ (ε*n)^2 := by
      calc
        _ ≤ (n:ℝ) * (n * ε^2) := mul_le_mul_of_nonneg_left hV.le hn'.le
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left
      (word_exp_abs_lower r f hr hz hrp n (mul_pos he hn') ht) (pow_pos hP n).le).trans
        ((tilt n).1.trans (hsand n).1)
  have ha : ∀ᶠ n in atTop, 0 < a n :=
    (hl 1 zero_lt_one).mono (fun n h => lt_of_lt_of_le (mul_pos (pow_pos hP n) (Real.exp_pos _)) h)
  exact root_of_log_limit hP ha (exponent_of_sandwich hP hu hl)

end QuantumCommon

