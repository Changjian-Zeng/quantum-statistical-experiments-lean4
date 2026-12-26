import QuantumSpectral.Window
import Mathlib.Analysis.SpecificLimits.Normed

/-! Moving from sums to pointwise alternatives with subexponential cardinalities. -/
namespace QuantumSpectral
open Filter

private theorem move_scale (u e : ℝ) (n : ℕ) :
    scale e n * scale (u-e) n = scale u n := by
  rw [scale, scale, scale, ← Real.exp_add]
  congr 1
  ring

theorem avoid {α : ℕ → Type} [∀ n, Fintype (α n)] (o : Bool) (d r : ℝ)
    (x y : (n : ℕ) → α n → ℝ) (hx : ∀ n i, 0 ≤ x n i) (hy : ∀ n i, 0 ≤ y n i)
    (card : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (Fintype.card (α n) : ℝ) ≤ scale ε n) :
    (∃ u > d, ∃ v > r, Occ o (fun n =>
      (∑ i, min (scale u n * x n i) (scale v n * y n i)) ≤ 1)) ↔
    ∃ u > d, ∃ v > r, Occ o (fun n =>
      ∀ i, scale u n * x n i ≤ 1 ∨ scale v n * y n i ≤ 1) := by
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    refine ⟨u,hu,v,hv,h.mono ?_⟩
    intro n bound i
    have pos (j : α n) (_ : j ∈ Finset.univ) :
        0 ≤ min (scale u n * x n j) (scale v n * y n j) :=
      le_min (mul_nonneg (scale_pos _ _).le (hx n j)) (mul_nonneg (scale_pos _ _).le (hy n j))
    exact min_le_iff.mp ((Finset.single_le_sum pos (Finset.mem_univ i)).trans bound)
  · rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨e,he,slack⟩ := exists_between (lt_min (sub_pos.mpr hu) (sub_pos.mpr hv))
    obtain ⟨a,b⟩ := lt_min_iff.mp slack
    refine ⟨u-e,by linarith,v-e,by linarith,(h.and_eventually (card e he)).mono ?_⟩
    rintro n ⟨bound,size⟩
    apply (mul_le_mul_iff_right₀ (scale_pos e n)).mp
    rw [mul_one, Finset.mul_sum]
    refine le_trans (b := ∑ _ : α n, (1 : ℝ)) ?_ (by simpa using size)
    apply Finset.sum_le_sum
    intro i _
    rcases bound i with left | right
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (scale_pos e n).le).trans ?_
      rw [← mul_assoc, move_scale]
      exact left
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (scale_pos e n).le).trans ?_
      rw [← mul_assoc, move_scale]
      exact right

theorem poly_scale (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)^k ≤ scale ε n := by
  have pos := Real.exp_pos ε
  have small := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (Real.one_lt_exp_iff.mpr he)
  have bound := (tendsto_add_atTop_nat 1).eventually (small.bound (inv_pos.mpr pos))
  refine bound.mono fun n hn => ?_
  change ‖((↑(n+1) : ℝ) ^ k)‖ ≤ (Real.exp ε)⁻¹ * ‖Real.exp ε ^ (n+1)‖ at hn
  rw [Nat.cast_add, Nat.cast_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), pow_succ', inv_mul_cancel_left₀ pos.ne'] at hn
  rw [scale, Real.exp_nat_mul]
  exact hn

end QuantumSpectral
