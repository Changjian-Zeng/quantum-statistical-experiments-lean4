import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity

/-! A uniform estimate for a radial truncation of a bounded polynomial. -/
namespace QuantumSpectral
open Finset

private theorem radial_sum {r Q C : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hQ : 0 ≤ Q) (hc : 0 ≤ C) {M : ℕ} (s : Finset ℕ) (hs : s ⊆ range M)
    (f : ℕ → ℂ) (h : ∀ j ∈ s, ‖f j‖ ≤ Q * r^j * C) :
    ‖∑ j ∈ s, f j‖ ≤ C/(1-r) * Q := by
  have geom : ∑ j ∈ range M, r^j ≤ 1/(1-r) := by
    rw [le_div_iff₀ (sub_pos.mpr hu), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hr _)
  calc
    _ ≤ ∑ j ∈ s, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, Q * r^j * C := sum_le_sum h
    _ ≤ ∑ j ∈ range M, Q * r^j * C :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = Q * (∑ j ∈ range M, r^j) * C := by rw [← sum_mul, ← mul_sum]
    _ ≤ Q * (1/(1-r)) * C := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left geom hQ) hc
    _ = C/(1-r) * Q := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      ac_rfl

theorem radial_tail {t q C : ℝ} (ht : 0<t) (hq : t<q) (hc : 0≤C)
    (n N : ℕ) (p : ℂ) (a : ℕ → ℂ) (bound : ∀ j, ‖a j‖ ≤ C)
    (stop : ∀ j, N<j → a j=0)
    (small : q < ‖p‖ → ‖p‖^n * ‖∑ j ∈ range (N+1), ((t:ℂ)/p)^j * a j‖ ≤ q^n) :
    ‖∑ j ∈ range (n+1), (t:ℂ)^j * p^(n-j) * a j‖ ≤ (1+C/(1-t/q))*q^n := by
  have qp := ht.trans hq
  have rp := div_nonneg ht.le qp.le
  have ru : t/q < 1 := (div_lt_one qp).mpr hq
  have qn := pow_nonneg qp.le n
  rw [add_mul, one_mul]
  rcases le_or_gt ‖p‖ q with lp | gp
  · refine le_trans ?_ (le_add_of_nonneg_left qn)
    apply radial_sum rp ru qn hc _ (Subset.rfl (s := range (n+1)))
    intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have eq : q^n * (t/q)^j = t^j * q^(n-j) := by
      rw [← pow_sub_mul_pow q le, mul_assoc, ← mul_pow, mul_div_cancel₀ _ qp.ne', mul_comm]
    rw [eq, Complex.norm_mul, Complex.norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) lp _) (pow_nonneg ht.le _))
      (bound j) (norm_nonneg _) (by positivity)
  have pp := qp.trans gp
  have pn : p ≠ 0 := norm_pos_iff.mp pp
  let f (j : ℕ) := p^n * (((t:ℂ)/p)^j * a j)
  let S := range (n+N+1)
  have incl : range (n+1) ⊆ S := range_mono (by omega)
  have head : (∑ j ∈ range (n+1), (t:ℂ)^j * p^(n-j) * a j) =
      ∑ j ∈ range (n+1), f j := by
    refine sum_congr rfl fun j hj => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    unfold f
    rw [← mul_assoc, div_pow, ← pow_sub_mul_pow p le, mul_assoc _ (p^j),
      mul_div_cancel₀ _ (pow_ne_zero j pn), mul_comm (p^(n-j))]
  have whole : ‖∑ j ∈ S, f j‖ ≤ q^n := by
    have eq : ∑ j ∈ range (N+1), f j = ∑ j ∈ S, f j := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      have hN : N < j := by rw [mem_range] at hj; omega
      simp [f, stop j hN]
    rw [← eq]
    unfold f
    rw [← mul_sum, Complex.norm_mul, Complex.norm_pow]
    exact small gp
  have tail : ‖∑ j ∈ S \ range (n+1), f j‖ ≤ C/(1-t/q) * q^n := by
    apply radial_sum rp ru qn hc _ (sdiff_subset (s := S))
    intro j hj
    have hj' := (mem_sdiff.mp hj).2
    rw [mem_range] at hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
    unfold f
    rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_mul, Complex.norm_pow, Complex.norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, ← mul_assoc, pow_add, pow_add, ← mul_assoc,
      ← mul_pow, mul_div_cancel₀ _ pp.ne', ← mul_assoc (q^n), ← mul_pow,
      mul_div_cancel₀ _ qp.ne']
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ht.le qp gp.le) _)
      (by positivity)) (bound _) (norm_nonneg _) (by positivity)
  have rest : (∑ j ∈ S, f j) - ∑ j ∈ S \ range (n+1), f j =
      ∑ j ∈ range (n+1), f j := sub_eq_of_eq_add' (sum_sdiff incl).symm
  rw [head, ← rest]
  exact (norm_sub_le _ _).trans (add_le_add whole tail)

end QuantumSpectral
