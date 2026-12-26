import QuantumCommon.RootLimit
import QuantumCommon.WordLower
import QuantumCommon.TiltWords
import QuantumCommon.PressureMin

/-! Exponential equivalence for any quantity between the overlap and
twice the overlap of the same two product laws. -/
namespace QuantumCommon
open Filter Real
variable {I : Type} [Fintype I] {p d : I → ℝ}

theorem overlap_root_limit (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (h₀ : ∑ i, p i = 1) (h₁ : ∑ i, p i * d i = 1) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, (∀ t, pressure p d s ≤ pressure p d t) ∧
      0 < pressure p d s ∧
      ∀ a : ℕ → ℝ, (∀ n, overlap p d n ≤ a n ∧ a n ≤ 2 * overlap p d n) →
        Tendsto (fun n : ℕ => (a n) ^ (1 / (n:ℝ))) atTop (nhds (pressure p d s)) := by
  obtain ⟨s,hs,hmin,hdv⟩ := pressure_min_interior hp hd h₀ h₁
  have hne : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at h₀
    exact zero_ne_one h₀
  have hP : 0 < pressure p d s :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (Real.exp_pos _)) hne
  refine ⟨s,hs,hmin,hP,?_⟩
  intro a hsand
  let r := fun i => p i * Real.exp (s * Real.log (d i)) / pressure p d s
  let f := fun i => Real.log (d i)
  have hr : ∑ i, r i = 1 := by
    unfold r
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have hz : ∑ i, r i * f i = 0 := by
    simp only [r, f, div_mul_eq_mul_div, ← Finset.sum_div, hdv, zero_div]
  have hrp : ∀ i, 0 ≤ r i := fun i =>
    (div_pos (mul_pos (hp i) (Real.exp_pos _)) hP).le
  have tilt := tilt_bounds hp hd (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩) hP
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
