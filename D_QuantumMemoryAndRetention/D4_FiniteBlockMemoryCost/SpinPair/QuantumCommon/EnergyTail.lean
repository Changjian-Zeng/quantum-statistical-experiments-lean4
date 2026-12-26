import QuantumCommon.EnergyWeight
import Mathlib.Algebra.Ring.GeomSum

/-! A finite tail estimate uniform in the threshold and the set of retained indices. -/
namespace QuantumCommon

theorem spin_weight_tail (S : Finset ℕ) {p E t : ℝ} {n b : ℕ}
    (hp : 0 < p) (hq : p < 1/2) (hb : 2*b ≤ n)
    (hi : ∀ i ∈ S, i ≤ n-2*b)
    (ht : ∀ i ∈ S, t ≤ E + spinSlope p * (i : ℝ)) :
    ∑ i ∈ S, spinWeight p n b i ≤
      spinWeight p n b 0 * Real.exp (E-t) / (1-p/(1-p)) := by
  let r := p/(1-p)
  have hr : 0 < r := div_pos hp (by linarith)
  have hlt : r < 1 := (div_lt_one (by linarith : 0 < 1-p)).mpr (by linarith)
  have hw := spin_weight_pos hp hq hb (Nat.zero_le _)
  have hd := sub_pos.mpr hlt
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    exact div_nonneg (mul_nonneg hw.le (Real.exp_pos _).le) hd.le
  let R := S.min' hS
  let N := n-2*b+1
  have hR : R ∈ S := S.min'_mem hS
  have hN : R ≤ N := (hi R hR).trans (Nat.le_succ _)
  have hsub : S ⊆ Finset.Ico R N := fun i h =>
    Finset.mem_Ico.mpr ⟨S.min'_le i h, Nat.lt_succ_of_le (hi i h)⟩
  have hpow (i : ℕ) : r^i = Real.exp (-spinSlope p * (i : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, spin_slope_ratio hp hq]
  have he : r^R ≤ Real.exp (E-t) := by
    rw [hpow, Real.exp_le_exp]
    linarith [ht R hR]
  have hg : ∑ i ∈ Finset.Ico R N, r^i ≤ Real.exp (E-t) / (1-r) := by
    apply (le_div_iff₀ hd).mpr
    have h := geom_sum_mul r N
    rw [← Finset.sum_range_add_sum_Ico (fun i => r^i) hN, add_mul, geom_sum_mul] at h
    linarith only [h, he, pow_nonneg hr.le N]
  calc
    _ = ∑ i ∈ S, spinWeight p n b 0 * r^i := by
      exact Finset.sum_congr rfl fun i h => by rw [hpow, spin_weight_exp hp hq hb (hi i h)]
    _ = spinWeight p n b 0 * (∑ i ∈ S, r^i) := by rw [Finset.mul_sum]
    _ ≤ spinWeight p n b 0 * (Real.exp (E-t) / (1-r)) :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => pow_nonneg hr.le i)).trans hg) hw.le
    _ = _ := by rw [← mul_div_assoc]

end QuantumCommon
