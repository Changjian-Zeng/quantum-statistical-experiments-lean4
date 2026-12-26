import QuantumSpectral.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace QuantumSpectral
open Set

private theorem minimizing_slope (K a b : ℝ) (hk : 0 < K) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (s-t)*(2*K*t + a-b) := by
  by_cases lo : b ≤ a
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, fun s hs => ?_⟩
    simpa using mul_nonneg hs.1 (sub_nonneg.mpr lo)
  by_cases hi : a + 2*K ≤ b
  · refine ⟨1, right_mem_Icc.mpr zero_le_one, fun s hs => ?_⟩
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2) (by linarith)
  have den : 0 < 2*K := by positivity
  refine ⟨(b-a)/(2*K), ⟨div_nonneg (by linarith) den.le,
    (div_le_iff₀ den).mpr (by linarith)⟩, fun s _ => ?_⟩
  rw [mul_div_cancel₀ _ den.ne', sub_add_cancel, sub_self, mul_zero]

private theorem potential_at (K a b : ℝ) (hk : 0 < K)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    potential K a b ≤ s*a + (1-s)*b + K*(s^2-1) := by
  obtain ⟨t, _, slope⟩ := minimizing_slope K a b hk
  refine csInf_le ?_ ⟨s, hs, rfl⟩
  refine ⟨t*a + (1-t)*b + K*(t^2-1), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  nlinarith only [slope u hu, mul_nonneg hk.le (sq_nonneg (u-t))]

theorem potential_le (K a b : ℝ) (hk : 0 < K) : potential K a b ≤ min a b := by
  apply le_min
  · simpa using potential_at K a b hk 1 (right_mem_Icc.mpr zero_le_one)
  · have h := potential_at K a b hk 0 (left_mem_Icc.mpr zero_le_one)
    linarith

private theorem square_loss (K z w : ℝ) (hk : 0 < K) :
    0 ≤ K*z^2 + z*w + w^2/(4*K) := by
  field_simp
  nlinarith only [sq_nonneg (2*K*z + w)]

theorem potential_step (K a b : ℝ) (hk : 0 < K) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      potential K a b + (t*x + (1-t)*y) - (x-y)^2/(4*K) ≤ potential K (a+x) (b+y) := by
  obtain ⟨t, ht, slope⟩ := minimizing_slope K a b hk
  refine ⟨t, ht, fun x y => ?_⟩
  apply le_csInf
  · exact ⟨_, t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  nlinarith only [potential_at K a b hk t ht, slope s hs, square_loss K (s-t) (x-y) hk]

end QuantumSpectral
